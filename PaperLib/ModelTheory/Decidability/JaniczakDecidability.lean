module

public import PaperLib.ModelTheory.Decidability.JaniczakElimination

import PaperLib.Computability.Primrec.NormalForm
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Decidability, Oracle Reductions, and Essential Undecidability for Janiczak's Theory

This module completes the effective metamathematics of Janiczak's theory `theoryJ` and its
disjoint Boolean extensions `janiczExt B C` (`PaperLib.ModelTheory.Decidability.Janiczak`,
`PaperLib.ModelTheory.Decidability.JaniczakElimination`):

1. Primitive recursive Gödel coding of `JaniczakBoolExpr` (`encodeBoolExpr`, `isBoolExprCode`,
   `decodeBoolExpr`, `instPrimcodableJaniczakBoolExpr`) together with primitive recursive sentence
   translation `toSentenceCode`, atom upper bound `boundCode`, and bit-mask evaluator
   `evalMaskCode`.
2. An effective quantifier-elimination compiler `janiczCompile` (and `janiczCompileCode`)
   sending every `langEquiv`-sentence code to an equivalent `JaniczakBoolExpr` modulo `theoryJ`,
   proved computable via bounded search over `theoryJ.consequenceCodes`.
3. Decidability of `theoryJ` and all finite extensions `insert (conjBits n j) theoryJ`,
   relative decidability (Turing reducibility) of `(janiczExt B C).consequenceCodes` to any oracle
   computing `B` and `C`, recursive enumerability of `janiczExt B C` for RE `B, C`, and essential
   undecidability of `janiczExt B C` for computably inseparable `B, C`, yielding an explicit
   recursively enumerable, essentially undecidable theory of a single equivalence relation.

## Main declarations

- **Boolean expression coding**: `FirstOrder.Language.encodeBoolExpr`,
  `FirstOrder.Language.encodeBoolExpr_injective`, `FirstOrder.Language.isBoolExprCode`,
  `FirstOrder.Language.decodeBoolExpr`, `FirstOrder.Language.instPrimcodableJaniczakBoolExpr`,
  `FirstOrder.Language.toSentenceCode`, `FirstOrder.Language.primrec_toSentenceCode`,
  `FirstOrder.Language.primrec_encodeSentence_toSentence`,
  `FirstOrder.Language.primrec_bound_janiczakBoolExpr`,
  `FirstOrder.Language.primrec₂_eval_testBit`.
- **Effective quantifier-elimination compiler**: `FirstOrder.Language.janiczCompile`,
  `FirstOrder.Language.janiczCompileCode`, `FirstOrder.Language.janiczCompile_spec`,
  `FirstOrder.Language.janiczCompile_encodeSentence`,
  `FirstOrder.Language.janiczCompile_none_iff`,
  `FirstOrder.Language.computable_janiczCompile`,
  `FirstOrder.Language.computable_janiczCompileCode`.
- **Decidability, Turing reductions, and essential undecidability**:
  `FirstOrder.Language.isDecidable_theoryJ_insert_conjBits`,
  `FirstOrder.Language.isDecidable_theoryJ`,
  `FirstOrder.Language.computableIn_consequenceCodes_janiczExt`,
  `FirstOrder.Language.turingReducible_consequenceCodes_janiczExt`,
  `FirstOrder.Language.isRE_janiczExt`,
  `FirstOrder.Language.isEssentiallyUndecidable_janiczExt_of_computablyInseparable`,
  `FirstOrder.Language.exists_isRE_isEssentiallyUndecidable_janiczExt`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder
open scoped Computability

/-! ### 1. Effective Coding of `JaniczakBoolExpr` -/

private lemma pair_add_le (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b)
  rwa [Nat.unpair_pair] at h

private lemma lt_pair_two_left (a b : ℕ) : a < Nat.pair 2 (Nat.pair a b) := by
  have _ := pair_add_le a b; have _ := pair_add_le 2 (Nat.pair a b); omega

private lemma lt_pair_two_right (a b : ℕ) : b < Nat.pair 2 (Nat.pair a b) := by
  have _ := pair_add_le a b; have _ := pair_add_le 2 (Nat.pair a b); omega

private lemma list_map_range_getD (f : ℕ → ℕ) (c x : ℕ) :
    ((List.range c).map f).getD x 0 = if x < c then f x else 0 := by
  by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) :=
  (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [List.all_cons, ih]

/-- Injectively encode a `JaniczakBoolExpr` into `ℕ`. -/
def encodeBoolExpr : JaniczakBoolExpr → ℕ
  | .bot => 0
  | .atom n => Nat.pair 1 n
  | .imp e₁ e₂ => Nat.pair 2 (Nat.pair (encodeBoolExpr e₁) (encodeBoolExpr e₂))

@[simp] theorem encodeBoolExpr_bot : encodeBoolExpr .bot = 0 := by rfl

@[simp] theorem encodeBoolExpr_atom (n : ℕ) : encodeBoolExpr (.atom n) = Nat.pair 1 n := by rfl

@[simp] theorem encodeBoolExpr_imp (e₁ e₂ : JaniczakBoolExpr) :
    encodeBoolExpr (.imp e₁ e₂) = Nat.pair 2 (Nat.pair (encodeBoolExpr e₁) (encodeBoolExpr e₂)) :=
  by rfl

/-- `encodeBoolExpr` is injective. -/
theorem encodeBoolExpr_injective : Function.Injective encodeBoolExpr := by
  intro e₁ e₂ h
  induction e₁ generalizing e₂ with
  | bot =>
    cases e₂ with
    | bot => rfl
    | atom _ | imp _ _ =>
      have := congrArg (·.unpair.1) h
      simp [encodeBoolExpr] at this
  | atom n =>
    cases e₂ with
    | atom m =>
      have := congrArg (·.unpair.2) h
      simp only [encodeBoolExpr, Nat.unpair_pair] at this
      exact congrArg JaniczakBoolExpr.atom this
    | bot | imp _ _ =>
      have := congrArg (·.unpair.1) h
      simp [encodeBoolExpr] at this
  | imp a₁ b₁ iha ihb =>
    cases e₂ with
    | imp a₂ b₂ =>
      have hbody := congrArg (·.unpair.2) h
      simp only [encodeBoolExpr, Nat.unpair_pair] at hbody
      have hb1 := congrArg (·.unpair.1) hbody
      have hb2 := congrArg (·.unpair.2) hbody
      simp only [Nat.unpair_pair] at hb1 hb2
      exact congrArg₂ JaniczakBoolExpr.imp (iha hb1) (ihb hb2)
    | bot | atom _ =>
      have := congrArg (·.unpair.1) h
      simp [encodeBoolExpr] at this

private def boolExprRec {α : Type*} (f0 : α → ℕ) (f1 : α → ℕ → ℕ) (f2 : α → ℕ → ℕ → ℕ)
    (fdef : α → ℕ) (a : α) (c : ℕ) : ℕ :=
  match c.unpair.1 with
  | 0 => if c.unpair.2 = 0 then f0 a else fdef a
  | 1 => f1 a c.unpair.2
  | 2 =>
    let b := c.unpair.2
    let r₁ := if _ : b.unpair.1 < c then boolExprRec f0 f1 f2 fdef a b.unpair.1 else 0
    let r₂ := if _ : b.unpair.2 < c then boolExprRec f0 f1 f2 fdef a b.unpair.2 else 0
    f2 a r₁ r₂
  | _ => fdef a
termination_by c
decreasing_by
  all_goals
    have _ := Nat.unpair_add_le c
    have _ := Nat.unpair_add_le c.unpair.2
    omega

private lemma boolExprRec_zero {α : Type*} (f0 : α → ℕ) (f1 : α → ℕ → ℕ) (f2 : α → ℕ → ℕ → ℕ)
    (fdef : α → ℕ) (a : α) : boolExprRec f0 f1 f2 fdef a 0 = f0 a := by rw [boolExprRec]; simp

private lemma boolExprRec_atom {α : Type*} (f0 : α → ℕ) (f1 : α → ℕ → ℕ) (f2 : α → ℕ → ℕ → ℕ)
    (fdef : α → ℕ) (a : α) (n : ℕ) : boolExprRec f0 f1 f2 fdef a (Nat.pair 1 n) = f1 a n := by
  rw [boolExprRec]; simp

private lemma boolExprRec_imp {α : Type*} (f0 : α → ℕ) (f1 : α → ℕ → ℕ) (f2 : α → ℕ → ℕ → ℕ)
    (fdef : α → ℕ) (a : α) (c₁ c₂ : ℕ) :
    boolExprRec f0 f1 f2 fdef a (Nat.pair 2 (Nat.pair c₁ c₂)) =
      f2 a (boolExprRec f0 f1 f2 fdef a c₁) (boolExprRec f0 f1 f2 fdef a c₂) := by
  rw [boolExprRec]; simp [lt_pair_two_left c₁ c₂, lt_pair_two_right c₁ c₂]

private lemma primrec₂_boolExprRec {α : Type*} [Primcodable α] {f0 : α → ℕ} {f1 : α → ℕ → ℕ}
    {f2 : α → ℕ → ℕ → ℕ} {fdef : α → ℕ} (hf0 : Primrec f0) (hf1 : Primrec₂ f1)
    (hf2 : Primrec fun p : (α × ℕ) × ℕ ↦ f2 p.1.1 p.1.2 p.2) (hfdef : Primrec fdef) :
    Primrec₂ (boolExprRec f0 f1 f2 fdef) := by
  have hlen : Primrec fun p : α × List ℕ ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have ha : Primrec fun p : α × List ℕ ↦ p.1 := Primrec.fst
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hr1 := (Primrec.list_getD 0).comp Primrec.snd hb1
  have hr2 := (Primrec.list_getD 0).comp Primrec.snd hb2
  have hbr0 := Primrec.ite (Primrec.eq.comp hbody (Primrec.const 0)) (hf0.comp ha) (hfdef.comp ha)
  have hbr1 := hf1.comp ha hbody
  have hbr2 := hf2.comp ((ha.pair hr1).pair hr2)
  have hstep : Primrec₂ fun (a : α) (hist : List ℕ) ↦
      some (if hist.length.unpair.1 = 0 then
          if hist.length.unpair.2 = 0 then f0 a else fdef a
        else if hist.length.unpair.1 = 1 then f1 a hist.length.unpair.2
        else if hist.length.unpair.1 = 2 then
          f2 a (hist.getD hist.length.unpair.2.unpair.1 0)
            (hist.getD hist.length.unpair.2.unpair.2 0)
        else fdef a) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hbr0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hbr1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hbr2 (hfdef.comp ha))))).to₂
  refine Primrec.nat_strong_rec (boolExprRec f0 f1 f2 fdef) hstep fun a c ↦ ?_
  conv_rhs => rw [boolExprRec]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ <;> try (simp; done)
  have _ := Nat.unpair_add_le c
  have _ := Nat.unpair_add_le c.unpair.2
  have hlt1 : c.unpair.2.unpair.1 < c := by omega
  have hlt2 : c.unpair.2.unpair.2 < c := by omega
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.reduceEqDiff, hlt1, hlt2, ↓reduceDIte, list_map_range_getD]

/-- Computable Boolean recognizer for valid codes of `JaniczakBoolExpr`. -/
def isBoolExprCode (c : ℕ) : Bool :=
  boolExprRec (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ r₁ r₂ ↦ if r₁ = 1 ∧ r₂ = 1 then 1 else 0)
    (fun _ ↦ 0) () c == 1

/-- `isBoolExprCode` is primitive recursive. -/
theorem primrec_isBoolExprCode : Primrec isBoolExprCode := by
  have hf2 : Primrec fun p : (Unit × ℕ) × ℕ ↦ if p.1.2 = 1 ∧ p.2 = 1 then 1 else 0 :=
    Primrec.ite ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)).and
      (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 0)
  have hrec := primrec₂_boolExprRec (f2 := fun _ r₁ r₂ ↦ if r₁ = 1 ∧ r₂ = 1 then 1 else 0)
    (Primrec.const 1) (Primrec₂.const 1) hf2 (Primrec.const 0)
  exact (Primrec.beq.comp (hrec.comp (Primrec.const ()) Primrec.id) (Primrec.const 1)).of_eq
    fun _ ↦ rfl

/-- Total recursive decoder for `JaniczakBoolExpr` codes. -/
def decodeBoolExpr (c : ℕ) : Option JaniczakBoolExpr :=
  match c.unpair.1 with
  | 0 => if c.unpair.2 = 0 then some .bot else none
  | 1 => some (.atom c.unpair.2)
  | 2 =>
    if _ : c.unpair.2.unpair.1 < c ∧ c.unpair.2.unpair.2 < c then
      match decodeBoolExpr c.unpair.2.unpair.1, decodeBoolExpr c.unpair.2.unpair.2 with
      | some e₁, some e₂ => some (.imp e₁ e₂)
      | _, _ => none
    else none
  | _ => none
termination_by c
decreasing_by
  all_goals
    have _ := Nat.unpair_add_le c
    have _ := Nat.unpair_add_le c.unpair.2
    omega

/-- `decodeBoolExpr` is a left inverse to `encodeBoolExpr`. -/
@[simp] theorem decodeBoolExpr_encode (e : JaniczakBoolExpr) :
    decodeBoolExpr (encodeBoolExpr e) = some e := by
  induction e with
  | bot => rw [encodeBoolExpr_bot, decodeBoolExpr]; simp
  | atom n => rw [encodeBoolExpr_atom, decodeBoolExpr]; simp
  | imp e₁ e₂ ih₁ ih₂ =>
    rw [encodeBoolExpr_imp, decodeBoolExpr]
    simp [lt_pair_two_left (encodeBoolExpr e₁) (encodeBoolExpr e₂),
      lt_pair_two_right (encodeBoolExpr e₁) (encodeBoolExpr e₂), ih₁, ih₂]

/-- Soundness of `decodeBoolExpr` against `encodeBoolExpr`. -/
theorem decodeBoolExpr_eq_some_iff {c : ℕ} {e : JaniczakBoolExpr} :
    decodeBoolExpr c = some e ↔ encodeBoolExpr e = c := by
  constructor
  · intro h
    induction c using Nat.strong_induction_on generalizing e with
    | ind c ih =>
      rw [decodeBoolExpr] at h
      rcases htag : c.unpair.1 with _ | _ | _ | k
      · simp only [htag] at h
        split_ifs at h with hb
        · cases h
          rw [encodeBoolExpr_bot, ← Nat.pair_unpair c, htag, hb]
          rfl
      · simp only [htag, Option.some.injEq] at h
        subst h
        rw [encodeBoolExpr_atom]
        conv_rhs => rw [← Nat.pair_unpair c, htag]
      · simp only [htag] at h
        split_ifs at h with hlt
        · cases hd1 : decodeBoolExpr c.unpair.2.unpair.1 with
          | none => simp [hd1] at h
          | some e₁ =>
            cases hd2 : decodeBoolExpr c.unpair.2.unpair.2 with
            | none => simp [hd1, hd2] at h
            | some e₂ =>
              simp only [hd1, hd2, Option.some.injEq] at h
              subst h
              rw [encodeBoolExpr_imp, ih _ hlt.1 hd1, ih _ hlt.2 hd2, Nat.pair_unpair]
              conv_rhs => rw [← Nat.pair_unpair c, htag]
      · simp [htag] at h
  · rintro rfl
    exact decodeBoolExpr_encode e

/-- Characterization of `isBoolExprCode c = true` as an encoded `JaniczakBoolExpr`. -/
theorem isBoolExprCode_iff {c : ℕ} : isBoolExprCode c = true ↔ ∃ e, encodeBoolExpr e = c := by
  constructor
  · intro h
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      rw [isBoolExprCode, beq_iff_eq, boolExprRec] at h
      rcases htag : c.unpair.1 with _ | _ | _ | k
      · simp only [htag] at h
        split_ifs at h with hb
        · refine ⟨.bot, ?_⟩
          rw [encodeBoolExpr_bot]
          conv_rhs => rw [← Nat.pair_unpair c, htag, hb]
          rfl
      · refine ⟨.atom c.unpair.2, ?_⟩
        rw [encodeBoolExpr_atom]
        conv_rhs => rw [← Nat.pair_unpair c, htag]
      · have _ := Nat.unpair_add_le c
        have _ := Nat.unpair_add_le c.unpair.2
        have hlt1 : c.unpair.2.unpair.1 < c := by omega
        have hlt2 : c.unpair.2.unpair.2 < c := by omega
        simp only [htag, hlt1, hlt2, ↓reduceDIte] at h
        split_ifs at h with hr
        · obtain ⟨e₁, he₁⟩ := ih _ hlt1 (by simp [isBoolExprCode, hr.1])
          obtain ⟨e₂, he₂⟩ := ih _ hlt2 (by simp [isBoolExprCode, hr.2])
          refine ⟨.imp e₁ e₂, ?_⟩
          rw [encodeBoolExpr_imp, he₁, he₂, Nat.pair_unpair]
          conv_rhs => rw [← Nat.pair_unpair c, htag]
      · simp [htag] at h
  · rintro ⟨e, rfl⟩
    induction e with
    | bot => simp [isBoolExprCode, boolExprRec_zero]
    | atom n => simp [isBoolExprCode, boolExprRec_atom]
    | imp e₁ e₂ ih₁ ih₂ =>
      simp only [isBoolExprCode, beq_iff_eq] at ih₁ ih₂ ⊢
      rw [encodeBoolExpr_imp, boolExprRec_imp]
      simp [ih₁, ih₂]

/-- Canonical `Primcodable` instance for `JaniczakBoolExpr`. -/
instance instPrimcodableJaniczakBoolExpr : Primcodable JaniczakBoolExpr where
  encode := encodeBoolExpr
  decode := decodeBoolExpr
  encodek := decodeBoolExpr_encode
  prim := by
    let _ : Encodable JaniczakBoolExpr := ⟨encodeBoolExpr, decodeBoolExpr, decodeBoolExpr_encode⟩
    refine Primrec.nat_iff.1 ((Primrec.ite (Primrec.eq.comp primrec_isBoolExprCode
      (Primrec.const true)) Primrec.succ (Primrec.const 0)).of_eq fun c ↦ ?_)
    by_cases hc : isBoolExprCode c = true
    · obtain ⟨e, he⟩ := isBoolExprCode_iff.1 hc
      have hd : decodeBoolExpr c = some e := decodeBoolExpr_eq_some_iff.2 he
      change (if isBoolExprCode c = true then c.succ else 0) = Encodable.encode (decodeBoolExpr c)
      rw [hd, Encodable.encode_some]
      simp [hc, he, show Encodable.encode e = encodeBoolExpr e from rfl]
    · have hc' : isBoolExprCode c = false := Bool.eq_false_iff.2 hc
      have hd : decodeBoolExpr c = none := by
        cases hd' : decodeBoolExpr c with
        | none => rfl
        | some e =>
          exact False.elim (hc (isBoolExprCode_iff.2 ⟨e, decodeBoolExpr_eq_some_iff.1 hd'⟩))
      change (if isBoolExprCode c = true then c.succ else 0) = Encodable.encode (decodeBoolExpr c)
      rw [hd, Encodable.encode_none]
      simp [hc']

/-- Primitive recursive sentence-code translation on encoded `JaniczakBoolExpr` values. -/
def toSentenceCode (c : ℕ) : ℕ :=
  boolExprRec (fun _ ↦ falsumCode) (fun _ n ↦ encodeSentence (sentA n))
    (fun _ r₁ r₂ ↦ impCode r₁ r₂) (fun _ ↦ 0) () c

/-- `toSentenceCode` agrees with `encodeSentence ∘ JaniczakBoolExpr.toSentence` on valid codes. -/
theorem toSentenceCode_encode (e : JaniczakBoolExpr) :
    toSentenceCode (encodeBoolExpr e) = encodeSentence e.toSentence := by
  induction e with
  | bot =>
    rw [toSentenceCode, encodeBoolExpr_bot, boolExprRec_zero, JaniczakBoolExpr.toSentence_bot]
    rfl
  | atom n =>
    rw [toSentenceCode, encodeBoolExpr_atom, boolExprRec_atom, JaniczakBoolExpr.toSentence_atom]
  | imp e₁ e₂ ih₁ ih₂ =>
    rw [toSentenceCode, encodeBoolExpr_imp, boolExprRec_imp, JaniczakBoolExpr.toSentence_imp]
    change impCode (toSentenceCode (encodeBoolExpr e₁)) (toSentenceCode (encodeBoolExpr e₂)) = _
    rw [ih₁, ih₂]
    simp only [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_imp]

/-- `toSentenceCode` is primitive recursive. -/
theorem primrec_toSentenceCode : Primrec toSentenceCode :=
  (primrec₂_boolExprRec (Primrec.const falsumCode)
    (primrec_encodeSentence_sentA.comp Primrec.snd).to₂
    (primrec₂_impCode.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 0)).comp (Primrec.const ()) Primrec.id

/-- `e ↦ encodeSentence e.toSentence` is primitive recursive on `JaniczakBoolExpr`. -/
theorem primrec_encodeSentence_toSentence :
    Primrec fun e : JaniczakBoolExpr ↦ encodeSentence e.toSentence :=
  (primrec_toSentenceCode.comp Primrec.encode).of_eq fun e ↦ toSentenceCode_encode e

/-- Primitive recursive atom-bound function on encoded `JaniczakBoolExpr` values. -/
def boundCode (c : ℕ) : ℕ :=
  boolExprRec (fun _ ↦ 0) (fun _ n ↦ n + 1) (fun _ r₁ r₂ ↦ max r₁ r₂) (fun _ ↦ 0) () c

/-- `boundCode` agrees with `JaniczakBoolExpr.bound` on valid codes. -/
theorem boundCode_encode (e : JaniczakBoolExpr) : boundCode (encodeBoolExpr e) = e.bound := by
  induction e with
  | bot => rw [boundCode, encodeBoolExpr_bot, boolExprRec_zero, JaniczakBoolExpr.bound_bot]
  | atom n => rw [boundCode, encodeBoolExpr_atom, boolExprRec_atom, JaniczakBoolExpr.bound_atom]
  | imp e₁ e₂ ih₁ ih₂ =>
    rw [boundCode, encodeBoolExpr_imp, boolExprRec_imp, JaniczakBoolExpr.bound_imp]
    exact congrArg₂ max ih₁ ih₂

/-- `JaniczakBoolExpr.bound` is primitive recursive. -/
theorem primrec_bound_janiczakBoolExpr : Primrec JaniczakBoolExpr.bound := by
  have hrec := primrec₂_boolExprRec (α := Unit) (f2 := fun _ r₁ r₂ ↦ max r₁ r₂)
    (Primrec.const 0) (Primrec.succ.comp (Primrec.snd : Primrec fun p : Unit × ℕ ↦ p.2)).to₂
    (Primrec.nat_max.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
  have hbound : Primrec boundCode := hrec.comp (Primrec.const ()) Primrec.id
  exact (hbound.comp Primrec.encode).of_eq fun e ↦ boundCode_encode e

/-- Primitive recursive Boolean evaluation of an encoded `JaniczakBoolExpr` against
`mask.testBit`. -/
def evalMaskCode (mask c : ℕ) : Bool :=
  boolExprRec (fun _ ↦ 0) (fun m n ↦ if m.testBit n then 1 else 0)
    (fun _ r₁ r₂ ↦ if r₁ ≠ 1 ∨ r₂ = 1 then 1 else 0) (fun _ ↦ 0) mask c == 1

private lemma evalMaskCode_step_eq (r₁ r₂ : ℕ) :
    ((if r₁ ≠ 1 ∨ r₂ = 1 then 1 else 0) == 1) = (!(r₁ == 1) || (r₂ == 1)) := by
  by_cases h1 : r₁ = 1 <;> by_cases h2 : r₂ = 1 <;> simp [h1, h2]

/-- `evalMaskCode` agrees with `JaniczakBoolExpr.eval mask.testBit` on valid codes. -/
theorem evalMaskCode_encode (mask : ℕ) (e : JaniczakBoolExpr) :
    evalMaskCode mask (encodeBoolExpr e) = e.eval mask.testBit := by
  induction e with
  | bot => simp [evalMaskCode, boolExprRec_zero]
  | atom n =>
    simp only [evalMaskCode, encodeBoolExpr_atom, boolExprRec_atom, JaniczakBoolExpr.eval_atom]
    cases mask.testBit n <;> rfl
  | imp e₁ e₂ ih₁ ih₂ =>
    rw [evalMaskCode, encodeBoolExpr_imp, boolExprRec_imp, JaniczakBoolExpr.eval_imp,
      ← ih₁, ← ih₂]
    exact evalMaskCode_step_eq _ _

/-- `(mask, e) ↦ e.eval mask.testBit` is binary primitive recursive. -/
theorem primrec₂_eval_testBit :
    Primrec₂ fun (mask : ℕ) (e : JaniczakBoolExpr) ↦ e.eval mask.testBit := by
  have hf1 : Primrec₂ fun m n : ℕ ↦ if m.testBit n then 1 else 0 :=
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_testBit.comp Primrec.fst Primrec.snd)
      (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)).to₂
  have hf2 : Primrec fun p : (ℕ × ℕ) × ℕ ↦ if p.1.2 ≠ 1 ∨ p.2 = 1 then 1 else 0 :=
    Primrec.ite ((Primrec.eq.not.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)).or
      (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 0)
  have hrec := primrec₂_boolExprRec (f2 := fun _ r₁ r₂ ↦ if r₁ ≠ 1 ∨ r₂ = 1 then 1 else 0)
    (Primrec.const 0) hf1 hf2 (Primrec.const 0)
  have hev : Primrec₂ evalMaskCode :=
    (Primrec.beq.comp (hrec.comp Primrec.fst Primrec.snd) (Primrec.const 1)).to₂
  exact (hev.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).to₂.of_eq fun _ _ ↦
    evalMaskCode_encode _ _

/-- Code constructor for biconditional `φ ⇔ ψ` (`(φ ⟹ ψ) ⊓ (ψ ⟹ φ)`). -/
def iffCode (a b : ℕ) : ℕ := andCode (impCode a b) (impCode b a)

/-- `iffCode` commutes with `encodeSentence` on biconditionals. -/
@[simp] theorem encodeSentence_iff (φ ψ : langEquiv.Sentence) :
    encodeSentence (φ ⇔ ψ) = iffCode (encodeSentence φ) (encodeSentence ψ) := by
  change encodeBoundedFormula ((φ ⟹ ψ) ⊓ (ψ ⟹ φ)) = _
  rw [encodeBoundedFormula_inf, encodeBoundedFormula_imp, encodeBoundedFormula_imp]
  rfl

/-- `iffCode` is binary primitive recursive. -/
theorem primrec₂_iffCode : Primrec₂ iffCode :=
  (primrec₂_andCode.comp (primrec₂_impCode.comp Primrec.fst Primrec.snd)
    (primrec₂_impCode.comp Primrec.snd Primrec.fst)).to₂

/-! ### 2. Effective Quantifier-Elimination Compiler `janiczCompile` -/

private lemma theoryJ_consequenceCodes_primrec₂ :
    ∃ R : ℕ → ℕ → Bool, Primrec₂ R ∧
      ∀ c : ℕ, theoryJ.consequenceCodes c ↔ ∃ w : ℕ, R c w = true :=
  rePred_iff_exists_primrec₂_bool.1 (Theory.isRE_consequenceCodes_of_isRE theoryJ_isRE)

private noncomputable def theoryJWitnessPred : ℕ → ℕ → Bool :=
  Classical.choose theoryJ_consequenceCodes_primrec₂

private lemma primrec₂_theoryJWitnessPred : Primrec₂ theoryJWitnessPred :=
  (Classical.choose_spec theoryJ_consequenceCodes_primrec₂).1

private lemma theoryJ_consequenceCodes_iff_witness (c : ℕ) :
    theoryJ.consequenceCodes c ↔ ∃ w : ℕ, theoryJWitnessPred c w = true :=
  (Classical.choose_spec theoryJ_consequenceCodes_primrec₂).2 c

private noncomputable def isSentenceCodeBool (c : ℕ) : Bool :=
  @decide (isSentenceCode langEquiv c) (Classical.propDecidable _)

private lemma isSentenceCodeBool_eq_true {c : ℕ} :
    isSentenceCodeBool c = true ↔ isSentenceCode langEquiv c := by
  classical
  simp [isSentenceCodeBool]

private lemma computable_isSentenceCodeBool : Computable isSentenceCodeBool := by
  classical
  exact (computablePred_isSentenceCode langEquiv).decide.of_eq fun _ ↦ rfl

private noncomputable def janiczWitnessPred (c p : ℕ) : Bool :=
  !(isSentenceCodeBool c) ||
    (isBoolExprCode p.unpair.1 &&
      theoryJWitnessPred (iffCode c (toSentenceCode p.unpair.1)) p.unpair.2)

private lemma exists_janiczWitness (c : ℕ) : ∃ p : ℕ, janiczWitnessPred c p = true := by
  by_cases hc : isSentenceCodeBool c = true
  · obtain ⟨σ, hσ⟩ := (isSentenceCode_iff c).1 (isSentenceCodeBool_eq_true.1 hc)
    obtain ⟨e, he⟩ := janicz σ
    have hcons : theoryJ.consequenceCodes (iffCode c (toSentenceCode (encodeBoolExpr e))) := by
      rw [← hσ, toSentenceCode_encode, ← encodeSentence_iff,
        Theory.consequenceCodes_encodeSentence_iff]
      exact he
    obtain ⟨w, hw⟩ := (theoryJ_consequenceCodes_iff_witness _).1 hcons
    refine ⟨Nat.pair (encodeBoolExpr e) w, ?_⟩
    simp [janiczWitnessPred, isBoolExprCode_iff.2 ⟨e, rfl⟩, hw]
  · have hcf : isSentenceCodeBool c = false := Bool.eq_false_iff.2 hc
    exact ⟨0, by simp [janiczWitnessPred, hcf]⟩

private lemma computablePred_janiczWitness :
    ComputablePred fun q : ℕ × ℕ ↦ janiczWitnessPred q.1 q.2 = true := by
  have hc : Computable fun q : ℕ × ℕ ↦ janiczWitnessPred q.1 q.2 := by
    have hp1 : Computable fun q : ℕ × ℕ ↦ isBoolExprCode q.2.unpair.1 :=
      (primrec_isBoolExprCode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).to_comp
    have hp2 : Computable fun q : ℕ × ℕ ↦
        theoryJWitnessPred (iffCode q.1 (toSentenceCode q.2.unpair.1)) q.2.unpair.2 :=
      primrec₂_theoryJWitnessPred.to_comp.comp
        (primrec₂_iffCode.to_comp.comp Computable.fst
          (primrec_toSentenceCode.to_comp.comp
            (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))))
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))
    exact Primrec.or.to_comp.comp
      (Primrec.not.to_comp.comp (computable_isSentenceCodeBool.comp Computable.fst))
      (Primrec.and.to_comp.comp hp1 hp2)
  exact (Computable.computablePred (p := fun q : ℕ × ℕ ↦ janiczWitnessPred q.1 q.2 = true)
    ((Primrec.beq.to_comp.comp hc (Computable.const true)).of_eq fun _ ↦ by simp)).of_eq
    fun _ ↦ Iff.rfl

/-- Effective compiler sending a `langEquiv`-sentence code `c` to an equivalent
`JaniczakBoolExpr` modulo `theoryJ` (and `none` for non-sentence codes). -/
noncomputable def janiczCompile (c : ℕ) : Option JaniczakBoolExpr :=
  if isSentenceCodeBool c then
    decodeBoolExpr (Nat.find (exists_janiczWitness c)).unpair.1
  else none

/-- Code-level effective compiler returning `Option ℕ`. -/
noncomputable def janiczCompileCode (c : ℕ) : Option ℕ :=
  (janiczCompile c).map encodeBoolExpr

/-- `janiczCompile` returns `none` iff `c` is not a `langEquiv`-sentence code. -/
theorem janiczCompile_none_iff {c : ℕ} :
    janiczCompile c = none ↔ ¬ isSentenceCode langEquiv c := by
  rw [janiczCompile, ← isSentenceCodeBool_eq_true]
  split_ifs with hc
  · have hspec := Nat.find_spec (exists_janiczWitness c)
    rw [janiczWitnessPred] at hspec
    simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hspec
    obtain ⟨e, he⟩ := isBoolExprCode_iff.1 hspec.1
    rw [decodeBoolExpr_eq_some_iff.2 he]
    simp [hc]
  · simp [hc]

/-- Soundness and equivalence specification of `janiczCompile`. -/
theorem janiczCompile_spec {c : ℕ} {e : JaniczakBoolExpr} (hc : isSentenceCode langEquiv c)
    (hcomp : janiczCompile c = some e) :
    ∃ σ : langEquiv.Sentence, encodeSentence σ = c ∧ theoryJ ⊨ᵇ (σ ⇔ e.toSentence) := by
  have hc' : isSentenceCodeBool c = true := isSentenceCodeBool_eq_true.2 hc
  obtain ⟨σ, hσ⟩ := (isSentenceCode_iff c).1 hc
  have hspec := Nat.find_spec (exists_janiczWitness c)
  rw [janiczWitnessPred] at hspec
  simp only [hc', Bool.not_true, Bool.false_or, Bool.and_eq_true] at hspec
  simp only [janiczCompile, hc', ↓reduceIte] at hcomp
  have henc : encodeBoolExpr e = (Nat.find (exists_janiczWitness c)).unpair.1 :=
    decodeBoolExpr_eq_some_iff.1 hcomp
  have hcons : theoryJ.consequenceCodes (iffCode c (toSentenceCode (encodeBoolExpr e))) :=
    (theoryJ_consequenceCodes_iff_witness _).2 ⟨_, henc ▸ hspec.2⟩
  rw [← hσ, toSentenceCode_encode, ← encodeSentence_iff,
    Theory.consequenceCodes_encodeSentence_iff] at hcons
  exact ⟨σ, hσ, hcons⟩

/-- On every sentence code `encodeSentence σ`, `janiczCompile` succeeds and produces an equivalent
`JaniczakBoolExpr` modulo `theoryJ`. -/
theorem janiczCompile_encodeSentence (σ : langEquiv.Sentence) :
    ∃ e : JaniczakBoolExpr, janiczCompile (encodeSentence σ) = some e ∧
      theoryJ ⊨ᵇ (σ ⇔ e.toSentence) := by
  have hc : isSentenceCode langEquiv (encodeSentence σ) := (isSentenceCode_iff _).2 ⟨σ, rfl⟩
  cases hcomp : janiczCompile (encodeSentence σ) with
  | none => exact False.elim ((janiczCompile_none_iff.1 hcomp) hc)
  | some e =>
    obtain ⟨τ, hτ, hequiv⟩ := janiczCompile_spec hc hcomp
    have hst : τ = σ := encodeSentence_injective hτ
    subst hst
    exact ⟨e, rfl, hequiv⟩

/-- `janiczCompile` is computable. -/
theorem computable_janiczCompile : Computable janiczCompile := by
  have hfind : Computable fun c : ℕ ↦ Nat.find (exists_janiczWitness c) :=
    Computable.find computablePred_janiczWitness exists_janiczWitness
  have hsome : Computable fun c : ℕ ↦
      decodeBoolExpr (Nat.find (exists_janiczWitness c)).unpair.1 :=
    Primrec.decode.to_comp.comp (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hfind))
  exact (Computable.cond computable_isSentenceCodeBool hsome (Computable.const none)).of_eq
    fun c ↦ by cases hc : isSentenceCodeBool c <;> simp [janiczCompile, hc]

/-- `janiczCompileCode` is computable. -/
theorem computable_janiczCompileCode : Computable janiczCompileCode :=
  Computable.option_map computable_janiczCompile (Primrec.encode.to_comp.comp Computable.snd).to₂

/-! ### 3. Decidability, Oracle Reductions, and Essential Undecidability -/

private def checkBoolMask (e : JaniczakBoolExpr) (lB lC : List ℕ) : Bool :=
  (List.range (2 ^ e.bound)).all fun mask ↦
    (!(List.range e.bound).all fun i ↦
      (lB.getD i 0 == 0 || mask.testBit i) && (lC.getD i 0 == 0 || !mask.testBit i)) ||
    e.eval mask.testBit

private lemma primrec_checkBoolMask :
    Primrec fun p : JaniczakBoolExpr × (List ℕ × List ℕ) ↦ checkBoolMask p.1 p.2.1 p.2.2 := by
  let P := JaniczakBoolExpr × (List ℕ × List ℕ)
  have he : Primrec fun p : P ↦ p.1 := Primrec.fst
  have hlB : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hlC : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hb : Primrec fun p : P ↦ p.1.bound := primrec_bound_janiczakBoolExpr.comp he
  have hpow : Primrec fun p : P ↦ 2 ^ p.1.bound :=
    Primrec.nat_pow.comp (Primrec.const 2) hb
  have hinner : Primrec₂ fun (q : P × ℕ) (i : ℕ) ↦
      (q.1.2.1.getD i 0 == 0 || q.2.testBit i) &&
        (q.1.2.2.getD i 0 == 0 || !q.2.testBit i) := by
    have hq1 : Primrec fun r : (P × ℕ) × ℕ ↦ r.1.1 := Primrec.fst.comp Primrec.fst
    have hq2 : Primrec fun r : (P × ℕ) × ℕ ↦ r.1.2 := Primrec.snd.comp Primrec.fst
    have hi : Primrec fun r : (P × ℕ) × ℕ ↦ r.2 := Primrec.snd
    have hb1 := Primrec.beq.comp ((Primrec.list_getD 0).comp (hlB.comp hq1) hi) (Primrec.const 0)
    have hc1 := Primrec.beq.comp ((Primrec.list_getD 0).comp (hlC.comp hq1) hi) (Primrec.const 0)
    have hbit := Primrec.nat_testBit.comp hq2 hi
    exact (Primrec.and.comp (Primrec.or.comp hb1 hbit)
      (Primrec.or.comp hc1 (Primrec.not.comp hbit))).to₂
  have hcompat : Primrec₂ fun (p : P) (mask : ℕ) ↦
      (List.range p.1.bound).all fun i ↦
        (p.2.1.getD i 0 == 0 || mask.testBit i) && (p.2.2.getD i 0 == 0 || !mask.testBit i) :=
    (primrec_list_all (Primrec.list_range.comp (hb.comp Primrec.fst)) hinner).to₂
  have hbody : Primrec₂ fun (p : P) (mask : ℕ) ↦
      (!(List.range p.1.bound).all fun i ↦
        (p.2.1.getD i 0 == 0 || mask.testBit i) && (p.2.2.getD i 0 == 0 || !mask.testBit i)) ||
      p.1.eval mask.testBit :=
    (Primrec.or.comp (Primrec.not.comp (hcompat.comp Primrec.fst Primrec.snd))
      (primrec₂_eval_testBit.comp Primrec.snd (he.comp Primrec.fst))).to₂
  exact (primrec_list_all (Primrec.list_range.comp hpow) hbody).of_eq fun _ ↦ rfl

private lemma all_compat_eq_true (e : JaniczakBoolExpr) (B C : Set ℕ) (mask : ℕ) :
    ((List.range e.bound).all fun i ↦
      (((List.range e.bound).map (B.indicator 1)).getD i 0 == 0 || mask.testBit i) &&
      (((List.range e.bound).map (C.indicator 1)).getD i 0 == 0 || !mask.testBit i)) = true ↔
    ∀ i < e.bound, (i ∈ B → mask.testBit i = true) ∧ (i ∈ C → mask.testBit i = false) := by
  classical
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true']
  refine forall₂_congr fun i hi ↦ ?_
  have hgetB : ((List.range e.bound).map (B.indicator 1)).getD i 0 = B.indicator 1 i := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hgetC : ((List.range e.bound).map (C.indicator 1)).getD i 0 = C.indicator 1 i := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hgetB, hgetC]
  by_cases hiB : i ∈ B <;> by_cases hiC : i ∈ C <;> simp [hiB, hiC]

private lemma checkBoolMask_iff (e : JaniczakBoolExpr) (B C : Set ℕ) :
    checkBoolMask e ((List.range e.bound).map (B.indicator 1))
        ((List.range e.bound).map (C.indicator 1)) = true ↔
      ∀ mask < 2 ^ e.bound,
        (∀ i < e.bound, (i ∈ B → mask.testBit i = true) ∧ (i ∈ C → mask.testBit i = false)) →
          e.eval mask.testBit = true := by
  simp only [checkBoolMask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine forall₂_congr fun mask _ ↦ ?_
  rw [Bool.eq_false_iff, ne_eq, all_compat_eq_true, ← imp_iff_not_or]

private lemma primrec_setIndicator_lt_testBit (n j : ℕ) (b : Bool) :
    Primrec ({ i : ℕ | i < n ∧ j.testBit i = b }.indicator 1 : ℕ → ℕ) :=
  (Primrec.ite ((Primrec.nat_lt.comp Primrec.id (Primrec.const n)).and
    (Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.const j) Primrec.id)
      (Primrec.const b))) (Primrec.const 1) (Primrec.const 0)).of_eq fun i ↦ by
    by_cases hi : i < n ∧ j.testBit i = b <;> simp [hi]

private lemma models_congr_equiv {T : langEquiv.Theory} {σ τ : langEquiv.Sentence}
    (heq : T ⊨ᵇ (σ ⇔ τ)) : T ⊨ᵇ σ ↔ T ⊨ᵇ τ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩ <;>
    have hm := (Sentence.realize_iff (↑M)).1 (heq.realize_sentence M)
  · exact hm.1 (h M)
  · exact hm.2 (h M)

/-- Every finite bit-pattern extension `insert (conjBits n j) theoryJ` is decidable. -/
theorem isDecidable_theoryJ_insert_conjBits (n j : ℕ) :
    (insert (conjBits n j) theoryJ).IsDecidable := by
  classical
  let B : Set ℕ := { i | i < n ∧ j.testBit i = true }
  let C : Set ℕ := { i | i < n ∧ j.testBit i = false }
  have hBC : Disjoint B C := Set.disjoint_left.2 fun i hiB hiC ↦ by
    have : (true : Bool) = false := hiB.2.symm.trans hiC.2
    cases this
  let pred : ℕ → Bool := fun c ↦
    ((janiczCompile c).map fun e ↦
      checkBoolMask e ((List.range e.bound).map (B.indicator 1))
        ((List.range e.bound).map (C.indicator 1))).getD false
  have hlistB : Primrec fun e : JaniczakBoolExpr ↦
      (List.range e.bound).map (B.indicator 1 : ℕ → ℕ) :=
    Primrec.list_map (Primrec.list_range.comp primrec_bound_janiczakBoolExpr)
      ((primrec_setIndicator_lt_testBit n j true).comp
        (Primrec.snd : Primrec fun _ : JaniczakBoolExpr × ℕ ↦ _)).to₂
  have hlistC : Primrec fun e : JaniczakBoolExpr ↦
      (List.range e.bound).map (C.indicator 1 : ℕ → ℕ) :=
    Primrec.list_map (Primrec.list_range.comp primrec_bound_janiczakBoolExpr)
      ((primrec_setIndicator_lt_testBit n j false).comp
        (Primrec.snd : Primrec fun _ : JaniczakBoolExpr × ℕ ↦ _)).to₂
  have hcheck : Computable fun e : JaniczakBoolExpr ↦
      checkBoolMask e ((List.range e.bound).map (B.indicator 1))
        ((List.range e.bound).map (C.indicator 1)) :=
    (primrec_checkBoolMask.comp (Primrec.id.pair (hlistB.pair hlistC))).to_comp
  have hcomp : Computable pred :=
    Primrec.option_getD.to_comp.comp
      (Computable.option_map computable_janiczCompile (hcheck.comp Computable.snd).to₂)
      (Computable.const false)
  refine (Computable.computablePred (p := fun c ↦ pred c = true)
    ((Primrec.beq.to_comp.comp hcomp (Computable.const true)).of_eq fun _ ↦ by simp)).of_eq
    fun c ↦ ?_
  constructor
  · intro hp
    cases hc : janiczCompile c with
    | none => simp [pred, hc] at hp
    | some e =>
      have hsc : isSentenceCode langEquiv c := by
        by_contra hns
        exact absurd (hc.symm.trans (janiczCompile_none_iff.2 hns)) (by simp)
      obtain ⟨σ, rfl, hequiv⟩ := janiczCompile_spec hsc hc
      simp only [pred, hc, Option.map_some, Option.getD_some, checkBoolMask_iff] at hp
      have hmodE : (insert (conjBits n j) theoryJ) ⊨ᵇ e.toSentence := by
        rw [Theory.models_sentence_iff]
        intro M
        have hMJ : (↑M : Type _) ⊨ theoryJ := M.is_model.mono (Set.subset_insert _ _)
        have hMcb : (↑M : Type _) ⊨ conjBits n j :=
          M.is_model.realize_of_mem _ (Set.mem_insert _ _)
        have himp : theoryJ ⊨ᵇ (conjBits n j ⟹ e.toSentence) := by
          rw [theoryJ_models_conjBits_imp_iff]
          intro v hv
          obtain ⟨mask, hlt, hmask⟩ := exists_mask_testBit_eq v e.bound
          rw [e.eval_congr_lt fun i hi ↦ (hmask i hi).symm]
          refine hp mask hlt fun i hi ↦ ?_
          rw [hmask i hi]
          exact ⟨fun hiB ↦ hv i hiB.1 ▸ hiB.2, fun hiC ↦ hv i hiC.1 ▸ hiC.2⟩
        exact ((Sentence.realize_imp (↑M)).1
          (himp.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc hMJ M.nonempty'))) hMcb
      have hequiv' : insert (conjBits n j) theoryJ ⊨ᵇ (σ ⇔ e.toSentence) :=
        Theory.models_sentence_iff.2 fun M ↦
          hequiv.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc
            (M.is_model.mono (Set.subset_insert _ _)) M.nonempty')
      exact (Theory.consequenceCodes_encodeSentence_iff _ σ).2
        ((models_congr_equiv hequiv').2 hmodE)
  · rintro ⟨σ, hmod, rfl⟩
    obtain ⟨e, hc, hequiv⟩ := janiczCompile_encodeSentence σ
    have hequiv' : insert (conjBits n j) theoryJ ⊨ᵇ (σ ⇔ e.toSentence) :=
      Theory.models_sentence_iff.2 fun M ↦
        hequiv.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc
          (M.is_model.mono (Set.subset_insert _ _)) M.nonempty')
    have hmodE : insert (conjBits n j) theoryJ ⊨ᵇ e.toSentence :=
      (models_congr_equiv hequiv').1 hmod
    have himp : theoryJ ⊨ᵇ (conjBits n j ⟹ e.toSentence) := by
      rw [Theory.models_sentence_iff]
      intro M
      rw [Sentence.realize_imp]
      intro hcb
      have hMin : (↑M : Type _) ⊨ insert (conjBits n j) theoryJ :=
        Theory.model_insert_iff.2 ⟨hcb, M.is_model⟩
      exact hmodE.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc hMin M.nonempty')
    rw [theoryJ_models_conjBits_imp_iff] at himp
    simp only [pred, hc, Option.map_some, Option.getD_some, checkBoolMask_iff]
    intro mask hlt hcompat
    let v : ℕ → Bool := fun i ↦ if i < e.bound then mask.testBit i else j.testBit i
    have hv : ∀ i < n, v i = j.testBit i := fun i hi ↦ by
      dsimp only [v]
      split_ifs with hb
      · cases hbit : j.testBit i
        · exact (hcompat i hb).2 ⟨hi, hbit⟩
        · exact (hcompat i hb).1 ⟨hi, hbit⟩
      · rfl
    rw [← e.eval_congr_lt (v₁ := v) (v₂ := mask.testBit) fun i hi ↦
      ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim]
    exact himp v hv

/-- Janiczak's theory `theoryJ` is decidable. -/
theorem isDecidable_theoryJ : theoryJ.IsDecidable := by
  refine (Theory.isDecidable_congr (T₁ := insert (conjBits 0 0) theoryJ) (T₂ := theoryJ)
    fun σ ↦ ?_).1 (isDecidable_theoryJ_insert_conjBits 0 0)
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun h M ↦ h (@Theory.ModelType.mk _ _ (↑M) M.struc
      (Theory.model_insert_iff.2 ⟨?_, M.is_model⟩) M.nonempty'),
    fun h M ↦ h (@Theory.ModelType.mk _ _ (↑M) M.struc
      (M.is_model.mono (Set.subset_insert _ _)) M.nonempty')⟩
  rw [realize_conjBits]
  intro i hi
  omega

/-- For disjoint sets `B, C` Turing reducible to `A`, the consequence codes of `janiczExt B C`
are computable relative to `A.oracle`. -/
theorem computableIn_consequenceCodes_janiczExt {A B C : Set ℕ} (hBC : Disjoint B C)
    (hB : B.oracle ≤ᵀ A.oracle) (hC : C.oracle ≤ᵀ A.oracle) :
    ComputableIn {A.oracle}
      (fun n ↦ @decide ((janiczExt B C).consequenceCodes n) (Classical.propDecidable _)) := by
  classical
  have hBind : ComputableIn {A.oracle} (B.indicator 1 : ℕ → ℕ) :=
    (Set.turingReducible_iff_computableIn_indicator B A.oracle).1 hB
  have hCind : ComputableIn {A.oracle} (C.indicator 1 : ℕ → ℕ) :=
    (Set.turingReducible_iff_computableIn_indicator C A.oracle).1 hC
  have heOf : ComputableIn {A.oracle} (fun c ↦ (janiczCompile c).getD .bot) :=
    (Primrec.option_getD.to_comp.comp computable_janiczCompile
      (Computable.const .bot)).computableIn
  have hokOf : ComputableIn {A.oracle}
      (fun c ↦ ((janiczCompile c).map fun _ ↦ true).getD false) :=
    (Primrec.option_getD.to_comp.comp
      (Computable.option_map computable_janiczCompile (Computable.const true).to₂)
      (Computable.const false)).computableIn
  have hbOf : ComputableIn {A.oracle} (fun c ↦ ((janiczCompile c).getD .bot).bound) :=
    primrec_bound_janiczakBoolExpr.to_comp.computableIn.comp heOf
  have hsnd : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ p.2) := Computable.snd.computableIn
  have hlB : ComputableIn {A.oracle}
      (fun c ↦ (List.range ((janiczCompile c).getD .bot).bound).map (B.indicator 1)) :=
    (ComputableIn₂.list_range_map (O := {A.oracle}) (f := fun (_ : ℕ) i ↦ B.indicator 1 i)
      (hBind.comp hsnd)).comp (Computable.id.computableIn.pair hbOf)
  have hlC : ComputableIn {A.oracle}
      (fun c ↦ (List.range ((janiczCompile c).getD .bot).bound).map (C.indicator 1)) :=
    (ComputableIn₂.list_range_map (O := {A.oracle}) (f := fun (_ : ℕ) i ↦ C.indicator 1 i)
      (hCind.comp hsnd)).comp (Computable.id.computableIn.pair hbOf)
  have hpred : ComputableIn {A.oracle} (fun c ↦
      ((janiczCompile c).map fun _ ↦ true).getD false &&
      checkBoolMask ((janiczCompile c).getD .bot)
        ((List.range ((janiczCompile c).getD .bot).bound).map (B.indicator 1))
        ((List.range ((janiczCompile c).getD .bot).bound).map (C.indicator 1))) :=
    Primrec.and.to_comp.computableIn.comp (hokOf.pair
      (primrec_checkBoolMask.to_comp.computableIn.comp (heOf.pair (hlB.pair hlC))))
  refine hpred.of_eq fun c ↦ congrArg Part.some ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · intro hp
    simp only [Bool.and_eq_true] at hp
    cases hc : janiczCompile c with
    | none => simp [hc] at hp
    | some e =>
      have hsc : isSentenceCode langEquiv c := by
        by_contra hns
        exact absurd (hc.symm.trans (janiczCompile_none_iff.2 hns)) (by simp)
      obtain ⟨σ, rfl, hequiv⟩ := janiczCompile_spec hsc hc
      simp only [hc, Option.getD_some, checkBoolMask_iff] at hp
      have hmodE : janiczExt B C ⊨ᵇ e.toSentence := (janiczExt_models_iff hBC e).2 hp.2
      have hequiv' : janiczExt B C ⊨ᵇ (σ ⇔ e.toSentence) :=
        Theory.models_sentence_iff.2 fun M ↦
          hequiv.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc
            (M.is_model.mono (Set.subset_union_left.trans Set.subset_union_left)) M.nonempty')
      exact (Theory.consequenceCodes_encodeSentence_iff _ σ).2
        ((models_congr_equiv hequiv').2 hmodE)
  · rintro ⟨σ, hmod, rfl⟩
    obtain ⟨e, hc, hequiv⟩ := janiczCompile_encodeSentence σ
    have hequiv' : janiczExt B C ⊨ᵇ (σ ⇔ e.toSentence) :=
      Theory.models_sentence_iff.2 fun M ↦
        hequiv.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc
          (M.is_model.mono (Set.subset_union_left.trans Set.subset_union_left)) M.nonempty')
    have hmodE : janiczExt B C ⊨ᵇ e.toSentence := (models_congr_equiv hequiv').1 hmod
    simp only [hc, Option.map_some, Option.getD_some, Bool.true_and, checkBoolMask_iff]
    exact (janiczExt_models_iff hBC e).1 hmodE

/-- For disjoint `B, C` Turing reducible to `A`, the consequence-code oracle of `janiczExt B C`
is Turing reducible to `A.oracle`. -/
theorem turingReducible_consequenceCodes_janiczExt {A B C : Set ℕ} (hBC : Disjoint B C)
    (hB : B.oracle ≤ᵀ A.oracle) (hC : C.oracle ≤ᵀ A.oracle) :
    { n | (janiczExt B C).consequenceCodes n }.oracle ≤ᵀ A.oracle := by
  classical
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hcomp := computableIn_consequenceCodes_janiczExt hBC hB hC
  have hind : ComputableIn {A.oracle}
      (fun n ↦ bif @decide ((janiczExt B C).consequenceCodes n) (Classical.propDecidable _)
        then (1 : ℕ) else 0) :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp.computableIn.comp hcomp
  refine hind.of_eq fun n ↦ congrArg Part.some ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Bool.cond_eq_ite, decide_eq_true_eq,
    Pi.one_apply]

private lemma isRE_image_of_rePred {P : Set ℕ} (hP : REPred (· ∈ P))
    (f : ℕ → langEquiv.Sentence) {fCode : ℕ → ℕ} (hfCode : Primrec fCode)
    (hfEq : ∀ i, encodeSentence (f i) = fCode i) :
    Theory.IsRE ({ σ : langEquiv.Sentence | ∃ i ∈ P, f i = σ } : langEquiv.Theory) := by
  rw [Theory.isRE_iff]
  obtain ⟨R, hR, hmem⟩ := rePred_iff_exists_primrec₂_bool.1 hP
  have hpred : ComputablePred fun p : ℕ × ℕ ↦
      R p.2.unpair.1 p.2.unpair.2 = true ∧ fCode p.2.unpair.1 = p.1 :=
    ComputablePred.and
      (Computable.computablePred (p := fun p : ℕ × ℕ ↦ R p.2.unpair.1 p.2.unpair.2 = true)
        ((Primrec.beq.comp (hR.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
          (Primrec.const true)).to_comp.of_eq fun _ ↦ by simp))
      (Computable.computablePred (p := fun p : ℕ × ℕ ↦ fCode p.2.unpair.1 = p.1)
        ((Primrec.eq.comp (hfCode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
          Primrec.fst).decide.to_comp))
  refine (ComputablePred.rePred_exists
    (p := fun c w ↦ R w.unpair.1 w.unpair.2 = true ∧ fCode w.unpair.1 = c)
    hpred).of_eq fun c ↦ ?_
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨f w.unpair.1, ⟨w.unpair.1, (hmem _).2 ⟨w.unpair.2, hw⟩, rfl⟩, hfEq _⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := (hmem i).1 hi
    exact ⟨Nat.pair i w, by simp [hw, hfEq]⟩

/-- For recursively enumerable `B, C : Set ℕ`, `janiczExt B C` is recursively enumerable. -/
theorem isRE_janiczExt {B C : Set ℕ} (hB : REPred (· ∈ B)) (hC : REPred (· ∈ C)) :
    (janiczExt B C).IsRE := by
  rw [janiczExt_def]
  refine (theoryJ_isRE.union (isRE_image_of_rePred hB sentA primrec_encodeSentence_sentA
    fun _ ↦ rfl)).union (isRE_image_of_rePred hC (fun i ↦ ∼(sentA i))
    (primrec_negCode.comp primrec_encodeSentence_sentA) fun i ↦ ?_)
  change encodeBoundedFormula (sentA i).not = _
  rw [encodeBoundedFormula_not, encodeSentence_def, encodeFormula_def]

/-- For computably inseparable sets `B, C : Set ℕ`, `janiczExt B C` is essentially undecidable. -/
theorem isEssentiallyUndecidable_janiczExt_of_computablyInseparable {B C : Set ℕ}
    (hsep : B.ComputablyInseparable C) : (janiczExt B C).IsEssentiallyUndecidable := by
  classical
  refine ⟨isSatisfiable_janiczExt hsep.disjoint, fun T' hsub hsat hdec ↦ ?_⟩
  let D : Set ℕ := { n | T' ⊨ᵇ sentA n }
  have hD : ComputablePred (· ∈ D) := by
    rw [Theory.isDecidable_iff] at hdec
    refine Computable.computablePred (p := fun n ↦ n ∈ D)
      ((hdec.decide.comp primrec_encodeSentence_sentA.to_comp).of_eq fun n ↦ ?_)
    rw [decide_eq_decide, Theory.consequenceCodes_encodeSentence_iff]
    rfl
  have hBD : B ⊆ D := fun n hn ↦
    Theory.models_sentence_iff.2 fun M ↦
      M.is_model.realize_of_mem _ (hsub (Or.inl (Or.inr ⟨n, hn, rfl⟩)))
  obtain ⟨n, hnD, hnC⟩ := hsep.inter_nonempty D hD hBD
  obtain ⟨M⟩ := hsat
  have hpos : (↑M : Type _) ⊨ sentA n := hnD.realize_sentence M
  have hneg : (↑M : Type _) ⊨ ∼(sentA n) :=
    M.is_model.realize_of_mem _ (hsub (Or.inr ⟨n, hnC, rfl⟩))
  exact (Sentence.realize_not (↑M)).1 hneg hpos

/-- Existence of a recursively enumerable, essentially undecidable theory in `langEquiv`. -/
theorem exists_isRE_isEssentiallyUndecidable_janiczExt :
    ∃ T : langEquiv.Theory, T.IsRE ∧ T.IsEssentiallyUndecidable := by
  obtain ⟨B, C, hB, hC, hsep⟩ := TauCeti.exists_computablyInseparable_rePred
  exact ⟨janiczExt B C, isRE_janiczExt hB hC,
    isEssentiallyUndecidable_janiczExt_of_computablyInseparable hsep⟩

end FirstOrder.Language
