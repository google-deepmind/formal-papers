module

public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
public import Mathlib.Computability.RE
public import TauCeti.ModelTheory.Algebra.Group.Basic

import Mathlib.Computability.Halting

/-!
# Effective First-Order Syntax and Theory Decidability

Effective Gödel coding of first-order syntax over computable languages `ComputableLanguage`,
computability of syntactic validity (`isTermCode`, `isBoundedFormulaCode`, `isSentenceCode`),
decidability / RE / essential and hereditary undecidability for first-order theories (including
finite-extension decidability, many-one computable reduction invariance, and the Tarski and
Ershov–Lavrov finite-subtheory criteria), standard `ComputableLanguage` instances, and non-vacuity
witnesses.

## Main declarations

- `ComputableLanguage`, `funcRange`, `relRange`; code constructors `varCode`..`exCode` with
  `Primrec` witnesses and strict subcode descent inequalities.
- `encodeTerm`, `encodeBoundedFormula`, `encodeFormula`, `encodeSentence`, `theoryCodes`,
  `isTermCode`, `isBoundedFormulaCode`, `isSentenceCode` with `ComputablePred` witnesses.
- `Theory.IsDeductivelyClosed`, `Theory.consequenceCodes`, `Theory.IsDecidable`, `Theory.IsRE`,
  `Theory.IsUndecidable`, `Theory.IsEssentiallyUndecidable`, `Theory.IsHereditarilyUndecidable`,
  `Theory.IsDecidable.union_finite`, `Theory.isDecidable_of_computable_reduction`,
  `Theory.isHereditarilyUndecidable_of_finite_essentiallyUndecidable`,
  `Theory.isHereditarilyUndecidable_of_finite_axiomatization`.
- `ComputableLanguage` instances for `empty`, `order`, `ring`, `semiring`, `group`, `sum`,
  `arithmetic`, `constantsOn`, `withConstants`, and `ComputableLanguage.ofFinite`.
- Witnesses: `isDecidable_singleton_bot`, `isDecidable_completeTheory_punit`,
  `exists_isSatisfiable_isUndecidable`, `not_isDeductivelyClosed_empty`.

## Source correspondence

- Layer 3 effective first-order syntax and theory decidability infrastructure, aligned with
  Tarski–Mostowski–Robinson and Ershov–Lavrov.

## References

* Émilie Charlier, Pierre Popoli, Michel Rigo, *Computing Expansions in Infinitely Many Cantor
  Real Bases via a Single Transducer*, arXiv:2507.04848 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Computable First-Order Languages -/

/-- A first-order language `L : Language.{0, 0}` is *computable* if its function and relation
symbols admit injective Gödel encodings into `ℕ` at every arity whose arity-tagged ranges
`(n, code)` are computable predicates on `ℕ × ℕ`. -/
class ComputableLanguage (L : Language.{0, 0}) where
  /-- Injective Gödel encoding of `n`-ary function symbols of `L` into `ℕ`. -/
  encodeFunc : ∀ {n : ℕ}, L.Functions n → ℕ
  /-- `encodeFunc` is injective at every arity `n`. -/
  encodeFunc_injective : ∀ {n : ℕ}, Function.Injective (encodeFunc (n := n))
  /-- Injective Gödel encoding of `n`-ary relation symbols of `L` into `ℕ`. -/
  encodeRel : ∀ {n : ℕ}, L.Relations n → ℕ
  /-- `encodeRel` is injective at every arity `n`. -/
  encodeRel_injective : ∀ {n : ℕ}, Function.Injective (encodeRel (n := n))
  /-- The arity-tagged range of function symbol codes is computable. -/
  computablePred_funcRange :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ f : L.Functions p.1, encodeFunc f = p.2
  /-- The arity-tagged range of relation symbol codes is computable. -/
  computablePred_relRange :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ r : L.Relations p.1, encodeRel r = p.2

/-- The arity-tagged range of encoded function symbols of a computable language `L`. -/
def funcRange (L : Language.{0, 0}) [ComputableLanguage L] : ℕ × ℕ → Prop :=
  fun p ↦ ∃ f : L.Functions p.1, ComputableLanguage.encodeFunc f = p.2
theorem funcRange_def (L : Language.{0, 0}) [ComputableLanguage L] :
    funcRange L = fun p ↦ ∃ f : L.Functions p.1, ComputableLanguage.encodeFunc f = p.2 := rfl
@[simp, grind =]
theorem funcRange_iff {L : Language.{0, 0}} [ComputableLanguage L] (p : ℕ × ℕ) :
    funcRange L p ↔ ∃ f : L.Functions p.1, ComputableLanguage.encodeFunc f = p.2 := Iff.rfl
/-- The arity-tagged function-symbol range of a computable language is computable. -/
theorem computablePred_funcRange (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (funcRange L) := ComputableLanguage.computablePred_funcRange

/-- The arity-tagged range of encoded relation symbols of a computable language `L`. -/
def relRange (L : Language.{0, 0}) [ComputableLanguage L] : ℕ × ℕ → Prop :=
  fun p ↦ ∃ r : L.Relations p.1, ComputableLanguage.encodeRel r = p.2
theorem relRange_def (L : Language.{0, 0}) [ComputableLanguage L] :
    relRange L = fun p ↦ ∃ r : L.Relations p.1, ComputableLanguage.encodeRel r = p.2 := rfl
@[simp, grind =]
theorem relRange_iff {L : Language.{0, 0}} [ComputableLanguage L] (p : ℕ × ℕ) :
    relRange L p ↔ ∃ r : L.Relations p.1, ComputableLanguage.encodeRel r = p.2 := Iff.rfl
/-- The arity-tagged relation-symbol range of a computable language is computable. -/
theorem computablePred_relRange (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (relRange L) := ComputableLanguage.computablePred_relRange

@[simp]
theorem encodeFunc_inj {L : Language.{0, 0}} [ComputableLanguage L] {n : ℕ} {f g : L.Functions n} :
    ComputableLanguage.encodeFunc f = ComputableLanguage.encodeFunc g ↔ f = g :=
  ComputableLanguage.encodeFunc_injective.eq_iff
@[simp]
theorem encodeRel_inj {L : Language.{0, 0}} [ComputableLanguage L] {n : ℕ} {r s : L.Relations n} :
    ComputableLanguage.encodeRel r = ComputableLanguage.encodeRel s ↔ r = s :=
  ComputableLanguage.encodeRel_injective.eq_iff

/-! ### 2. Effective Syntactic Code Constructors -/

section CodeConstructors

/-- Gödel code constructor for a variable term with variable index `v`. -/
def varCode (v : ℕ) : ℕ := Nat.pair 0 v
theorem varCode_def (v : ℕ) : varCode v = Nat.pair 0 v := rfl
/-- Gödel code constructor for a function-application term. -/
def funcCode (n f args : ℕ) : ℕ := Nat.pair 1 (Nat.pair n (Nat.pair f args))
theorem funcCode_def (n f args : ℕ) :
    funcCode n f args = Nat.pair 1 (Nat.pair n (Nat.pair f args)) := rfl
/-- Gödel code of the falsum formula `⊥`. -/
def falsumCode : ℕ := Nat.pair 0 0
theorem falsumCode_def : falsumCode = Nat.pair 0 0 := rfl
/-- Gödel code constructor for an equality atom `t₁ =' t₂`. -/
def equalCode (c₁ c₂ : ℕ) : ℕ := Nat.pair 1 (Nat.pair c₁ c₂)
theorem equalCode_def (c₁ c₂ : ℕ) : equalCode c₁ c₂ = Nat.pair 1 (Nat.pair c₁ c₂) := rfl
/-- Gödel code constructor for a relation atom. -/
def relCode (n r args : ℕ) : ℕ := Nat.pair 2 (Nat.pair n (Nat.pair r args))
theorem relCode_def (n r args : ℕ) :
    relCode n r args = Nat.pair 2 (Nat.pair n (Nat.pair r args)) := rfl
/-- Gödel code constructor for an implication `φ ⟹ ψ`. -/
def impCode (c₁ c₂ : ℕ) : ℕ := Nat.pair 3 (Nat.pair c₁ c₂)
theorem impCode_def (c₁ c₂ : ℕ) : impCode c₁ c₂ = Nat.pair 3 (Nat.pair c₁ c₂) := rfl
/-- Gödel code constructor for a universal quantification `∀' φ`. -/
def allCode (c : ℕ) : ℕ := Nat.pair 4 c
theorem allCode_def (c : ℕ) : allCode c = Nat.pair 4 c := rfl
/-- Gödel code constructor for negation `∼φ` (`φ ⟹ ⊥`). -/
def negCode (c : ℕ) : ℕ := impCode c falsumCode
theorem negCode_def (c : ℕ) : negCode c = impCode c falsumCode := rfl
/-- Gödel code of truth `⊤` (`∼⊥`). -/
def topCode : ℕ := negCode falsumCode
theorem topCode_def : topCode = negCode falsumCode := rfl
/-- Gödel code constructor for conjunction `φ ⊓ ψ` (`∼(φ ⟹ ∼ψ)`). -/
def andCode (c₁ c₂ : ℕ) : ℕ := negCode (impCode c₁ (negCode c₂))
theorem andCode_def (c₁ c₂ : ℕ) : andCode c₁ c₂ = negCode (impCode c₁ (negCode c₂)) := rfl
/-- Gödel code constructor for disjunction `φ ⊔ ψ` (`∼φ ⟹ ψ`). -/
def orCode (c₁ c₂ : ℕ) : ℕ := impCode (negCode c₁) c₂
theorem orCode_def (c₁ c₂ : ℕ) : orCode c₁ c₂ = impCode (negCode c₁) c₂ := rfl
/-- Gödel code constructor for existential quantification `∃' φ` (`∼∀' ∼φ`). -/
def exCode (c : ℕ) : ℕ := negCode (allCode (negCode c))
theorem exCode_def (c : ℕ) : exCode c = negCode (allCode (negCode c)) := rfl

/-- `varCode` is primitive recursive. -/
theorem primrec_varCode : Primrec varCode := Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
/-- `funcCode` (uncurried on `(ℕ × ℕ) × ℕ`) is primitive recursive. -/
theorem primrec_funcCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ funcCode p.1.1 p.1.2 p.2 :=
  Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
/-- `equalCode` is binary primitive recursive. -/
theorem primrec₂_equalCode : Primrec₂ equalCode :=
  Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)
/-- `relCode` (uncurried on `(ℕ × ℕ) × ℕ`) is primitive recursive. -/
theorem primrec_relCode : Primrec fun p : (ℕ × ℕ) × ℕ ↦ relCode p.1.1 p.1.2 p.2 :=
  Primrec₂.natPair.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
/-- `impCode` is binary primitive recursive. -/
theorem primrec₂_impCode : Primrec₂ impCode :=
  Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)
/-- `allCode` is primitive recursive. -/
theorem primrec_allCode : Primrec allCode := Primrec₂.natPair.comp (Primrec.const 4) Primrec.id
/-- `negCode` is primitive recursive. -/
theorem primrec_negCode : Primrec negCode :=
  primrec₂_impCode.comp Primrec.id (Primrec.const falsumCode)
/-- `andCode` is binary primitive recursive. -/
theorem primrec₂_andCode : Primrec₂ andCode :=
  primrec_negCode.comp (primrec₂_impCode.comp Primrec.fst (primrec_negCode.comp Primrec.snd))
/-- `orCode` is binary primitive recursive. -/
theorem primrec₂_orCode : Primrec₂ orCode :=
  primrec₂_impCode.comp (primrec_negCode.comp Primrec.fst) Primrec.snd
/-- `exCode` is primitive recursive. -/
theorem primrec_exCode : Primrec exCode :=
  primrec_negCode.comp (primrec_allCode.comp primrec_negCode)

private lemma add_le_pair (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b); rwa [Nat.unpair_pair] at h

private lemma lt_encode_list_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < Encodable.encode l := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    change x < (Nat.pair a (Encodable.encode t)).succ
    have h := add_le_pair a (Encodable.encode t)
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · have := ih hxt; omega

private lemma lt_tag_triple_of_mem {t n s : ℕ} (ht : 0 < t) {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < Nat.pair t (Nat.pair n (Nat.pair s (Encodable.encode l))) := by
  have := lt_encode_list_of_mem hx; have := add_le_pair s (Encodable.encode l)
  have := add_le_pair n (Nat.pair s (Encodable.encode l))
  have := add_le_pair t (Nat.pair n (Nat.pair s (Encodable.encode l))); omega

/-- Every argument code in the encoded list is strictly smaller than `funcCode`. -/
theorem lt_funcCode_of_mem {n f : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < funcCode n f (Encodable.encode l) := lt_tag_triple_of_mem Nat.one_pos hx
/-- The left subterm code is strictly smaller than `equalCode`. -/
theorem lt_equalCode_left (c₁ c₂ : ℕ) : c₁ < equalCode c₁ c₂ := by
  have := add_le_pair c₁ c₂; have := add_le_pair 1 (Nat.pair c₁ c₂); unfold equalCode; omega
/-- The right subterm code is strictly smaller than `equalCode`. -/
theorem lt_equalCode_right (c₁ c₂ : ℕ) : c₂ < equalCode c₁ c₂ := by
  have := add_le_pair c₁ c₂; have := add_le_pair 1 (Nat.pair c₁ c₂); unfold equalCode; omega
/-- Every argument code in the encoded list is strictly smaller than `relCode`. -/
theorem lt_relCode_of_mem {n r : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x < relCode n r (Encodable.encode l) := lt_tag_triple_of_mem (by omega) hx
/-- The antecedent code is strictly smaller than `impCode`. -/
theorem lt_impCode_left (c₁ c₂ : ℕ) : c₁ < impCode c₁ c₂ := by
  have := add_le_pair c₁ c₂; have := add_le_pair 3 (Nat.pair c₁ c₂); unfold impCode; omega
/-- The consequent code is strictly smaller than `impCode`. -/
theorem lt_impCode_right (c₁ c₂ : ℕ) : c₂ < impCode c₁ c₂ := by
  have := add_le_pair c₁ c₂; have := add_le_pair 3 (Nat.pair c₁ c₂); unfold impCode; omega
/-- The body code is strictly smaller than `allCode`. -/
theorem lt_allCode (c : ℕ) : c < allCode c := by
  have := add_le_pair 4 c; unfold allCode; omega

end CodeConstructors

/-! ### 3. Injective Gödel Encodings of First-Order Syntax -/

section SyntaxEncoding

variable {L : Language.{0, 0}} [ComputableLanguage L] {α : Type*} [Encodable α]

/-- Explicit total injective Gödel encoding of `L`-terms over any `Encodable` variable type `α`. -/
def encodeTerm : L.Term α → ℕ
  | .var a => varCode (Encodable.encode a)
  | .func (l := n) f ts =>
    funcCode n (ComputableLanguage.encodeFunc f)
      (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)))

@[simp, grind =]
theorem encodeTerm_var (a : α) :
    encodeTerm (Term.var a : L.Term α) = varCode (Encodable.encode a) := rfl
@[simp, grind =]
theorem encodeTerm_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    encodeTerm (Term.func f ts) = funcCode n (ComputableLanguage.encodeFunc f)
      (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := rfl

/-- `encodeTerm` is injective on `L.Term α` for every `Encodable` variable type `α`. -/
theorem encodeTerm_injective : Function.Injective (encodeTerm (L := L) (α := α)) := by
  intro t₁; induction t₁ with
  | var _ =>
    intro t₂ h; cases t₂ with
    | var _ =>
      simp only [encodeTerm, varCode, Nat.pair_eq_pair, true_and] at h
      exact congrArg Term.var (Encodable.encode_injective h)
    | func _ _ => simp [encodeTerm, varCode, funcCode] at h
  | @func _ f₁ _ ih =>
    intro t₂ h; cases t₂ with
    | var _ => simp [encodeTerm, varCode, funcCode] at h
    | @func _ f₂ _ =>
      simp only [encodeTerm, funcCode, Nat.pair_eq_pair, true_and] at h
      obtain ⟨rfl, hf, hargs⟩ := h
      obtain rfl : f₁ = f₂ := ComputableLanguage.encodeFunc_injective hf
      have hfn := List.ofFn_injective (Encodable.encode_injective hargs)
      exact congrArg (Term.func f₁) (funext fun i ↦ ih i (congrFun hfn i))

@[simp]
theorem encodeTerm_inj {t₁ t₂ : L.Term α} : encodeTerm t₁ = encodeTerm t₂ ↔ t₁ = t₂ :=
  encodeTerm_injective.eq_iff

/-- Casting bound-variable scope via `Fin.castLE` preserves `encodeTerm`. -/
theorem encodeTerm_relabel_castLE {m n : ℕ} (h : m ≤ n) (t : L.Term (α ⊕ Fin m)) :
    encodeTerm (t.relabel (Sum.map id (Fin.castLE h))) = encodeTerm t := by
  induction t with
  | var x => rcases x with _ | _ <;> rfl
  | func _ _ ih => simp only [Term.relabel, encodeTerm_func, ih]

/-- Explicit total injective Gödel encoding of bounded formulas `L.BoundedFormula α k` into `ℕ`,
independent of the ambient bound-variable scope `k`. -/
def encodeBoundedFormula : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum => falsumCode
  | _, .equal t₁ t₂ => equalCode (encodeTerm t₁) (encodeTerm t₂)
  | _, .rel (l := n) R ts =>
    relCode n (ComputableLanguage.encodeRel R)
      (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)))
  | _, .imp φ ψ => impCode (encodeBoundedFormula φ) (encodeBoundedFormula ψ)
  | _, .all φ => allCode (encodeBoundedFormula φ)

@[simp, grind =]
theorem encodeBoundedFormula_falsum {k : ℕ} :
    encodeBoundedFormula (BoundedFormula.falsum : L.BoundedFormula α k) = falsumCode := rfl
@[simp, grind =]
theorem encodeBoundedFormula_bot {k : ℕ} :
    encodeBoundedFormula (⊥ : L.BoundedFormula α k) = falsumCode := rfl
@[simp, grind =]
theorem encodeBoundedFormula_equal {k : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    encodeBoundedFormula (BoundedFormula.equal t₁ t₂) =
      equalCode (encodeTerm t₁) (encodeTerm t₂) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_bdEqual {k : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    encodeBoundedFormula (t₁.bdEqual t₂) = equalCode (encodeTerm t₁) (encodeTerm t₂) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_rel {k n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (α ⊕ Fin k)) :
    encodeBoundedFormula (BoundedFormula.rel R ts) = relCode n (ComputableLanguage.encodeRel R)
      (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_imp {k : ℕ} (φ ψ : L.BoundedFormula α k) :
    encodeBoundedFormula (φ.imp ψ) =
      impCode (encodeBoundedFormula φ) (encodeBoundedFormula ψ) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_all {k : ℕ} (φ : L.BoundedFormula α (k + 1)) :
    encodeBoundedFormula φ.all = allCode (encodeBoundedFormula φ) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_not {k : ℕ} (φ : L.BoundedFormula α k) :
    encodeBoundedFormula φ.not = negCode (encodeBoundedFormula φ) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_top {k : ℕ} :
    encodeBoundedFormula (⊤ : L.BoundedFormula α k) = topCode := rfl
@[simp, grind =]
theorem encodeBoundedFormula_inf {k : ℕ} (φ ψ : L.BoundedFormula α k) :
    encodeBoundedFormula (φ ⊓ ψ) =
      andCode (encodeBoundedFormula φ) (encodeBoundedFormula ψ) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_sup {k : ℕ} (φ ψ : L.BoundedFormula α k) :
    encodeBoundedFormula (φ ⊔ ψ) = orCode (encodeBoundedFormula φ) (encodeBoundedFormula ψ) := rfl
@[simp, grind =]
theorem encodeBoundedFormula_ex {k : ℕ} (φ : L.BoundedFormula α (k + 1)) :
    encodeBoundedFormula φ.ex = exCode (encodeBoundedFormula φ) := rfl

/-- `encodeBoundedFormula` is injective on `L.BoundedFormula α k` for every `α` and `k`. -/
theorem encodeBoundedFormula_injective {k : ℕ} :
    Function.Injective (encodeBoundedFormula (L := L) (α := α) (k := k)) := by
  intro φ₁; induction φ₁ with
  | falsum =>
    intro φ₂ h; cases φ₂ with
    | falsum => rfl
    | _ => simp [encodeBoundedFormula, falsumCode, equalCode, relCode, impCode, allCode] at h
  | equal _ _ =>
    intro φ₂ h; cases φ₂ with
    | equal _ _ =>
      simp only [encodeBoundedFormula, equalCode, Nat.pair_eq_pair, true_and] at h
      rw [encodeTerm_injective h.1, encodeTerm_injective h.2]
    | _ => simp [encodeBoundedFormula, falsumCode, equalCode, relCode, impCode, allCode] at h
  | @rel _ _ R₁ _ =>
    intro φ₂ h; cases φ₂ with
    | @rel _ _ R₂ _ =>
      simp only [encodeBoundedFormula, relCode, Nat.pair_eq_pair, true_and] at h
      obtain ⟨rfl, hR, hargs⟩ := h
      obtain rfl : R₁ = R₂ := ComputableLanguage.encodeRel_injective hR
      have hfn := List.ofFn_injective (Encodable.encode_injective hargs)
      exact congrArg (BoundedFormula.rel R₁) (funext fun i ↦ encodeTerm_injective (congrFun hfn i))
    | _ => simp [encodeBoundedFormula, falsumCode, equalCode, relCode, impCode, allCode] at h
  | imp _ _ ih₁ ih₂ =>
    intro φ₂ h; cases φ₂ with
    | imp _ _ =>
      simp only [encodeBoundedFormula, impCode, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp [encodeBoundedFormula, falsumCode, equalCode, relCode, impCode, allCode] at h
  | all _ ih =>
    intro φ₂ h; cases φ₂ with
    | all _ => simp only [encodeBoundedFormula, allCode, Nat.pair_eq_pair, true_and] at h; rw [ih h]
    | _ => simp [encodeBoundedFormula, falsumCode, equalCode, relCode, impCode, allCode] at h

@[simp]
theorem encodeBoundedFormula_inj {k : ℕ} {φ₁ φ₂ : L.BoundedFormula α k} :
    encodeBoundedFormula φ₁ = encodeBoundedFormula φ₂ ↔ φ₁ = φ₂ :=
  encodeBoundedFormula_injective.eq_iff

/-- Casting bound-variable scope via `BoundedFormula.castLE` preserves `encodeBoundedFormula`. -/
theorem encodeBoundedFormula_castLE {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    encodeBoundedFormula (φ.castLE h) = encodeBoundedFormula φ := by
  induction φ generalizing n with
  | falsum => rfl
  | equal _ _ =>
    simp only [BoundedFormula.castLE, encodeBoundedFormula_equal, encodeTerm_relabel_castLE]
  | rel _ _ =>
    simp only [BoundedFormula.castLE, encodeBoundedFormula_rel, Function.comp_apply,
      encodeTerm_relabel_castLE]
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.castLE, encodeBoundedFormula_imp, ih₁, ih₂]
  | all _ ih => simp only [BoundedFormula.castLE, encodeBoundedFormula_all, ih]

/-- Gödel encoding of `L`-formulas `L.Formula α`. -/
def encodeFormula (φ : L.Formula α) : ℕ := encodeBoundedFormula φ
theorem encodeFormula_def (φ : L.Formula α) : encodeFormula φ = encodeBoundedFormula φ := rfl
/-- `encodeFormula` is injective on `L.Formula α`. -/
theorem encodeFormula_injective : Function.Injective (encodeFormula (L := L) (α := α)) :=
  encodeBoundedFormula_injective
@[simp]
theorem encodeFormula_inj {φ₁ φ₂ : L.Formula α} :
    encodeFormula φ₁ = encodeFormula φ₂ ↔ φ₁ = φ₂ := encodeFormula_injective.eq_iff

end SyntaxEncoding

section SentenceEncoding

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- Gödel encoding of `L`-sentences `L.Sentence`. -/
def encodeSentence (σ : L.Sentence) : ℕ := encodeFormula σ
theorem encodeSentence_def (σ : L.Sentence) : encodeSentence σ = encodeFormula σ := rfl
/-- `encodeSentence` is injective on `L.Sentence`. -/
theorem encodeSentence_injective : Function.Injective (encodeSentence (L := L)) :=
  encodeFormula_injective
@[simp]
theorem encodeSentence_inj {σ₁ σ₂ : L.Sentence} :
    encodeSentence σ₁ = encodeSentence σ₂ ↔ σ₁ = σ₂ := encodeSentence_injective.eq_iff

/-- Folding `BoundedFormula.imp` over a list of sentences commutes with `encodeSentence` and
`impCode`. -/
theorem encodeSentence_foldr_imp (l : List L.Sentence) (σ : L.Sentence) :
    encodeSentence (l.foldr BoundedFormula.imp σ) =
      (l.map encodeSentence).foldr impCode (encodeSentence σ) := by
  induction l with
  | nil => rfl
  | cons ψ _ ih => exact congrArg (impCode (encodeSentence ψ)) ih

end SentenceEncoding

/-- The predicate of Gödel codes of sentences belonging to a theory `T`. -/
def theoryCodes (L : Language.{0, 0}) [ComputableLanguage L] (T : L.Theory) : ℕ → Prop :=
  fun n ↦ ∃ σ ∈ T, encodeSentence σ = n
theorem theoryCodes_def (L : Language.{0, 0}) [ComputableLanguage L] (T : L.Theory) :
    theoryCodes L T = fun n ↦ ∃ σ ∈ T, encodeSentence σ = n := rfl
@[simp, grind =]
theorem theoryCodes_iff {L : Language.{0, 0}} [ComputableLanguage L] (T : L.Theory) (n : ℕ) :
    theoryCodes L T n ↔ ∃ σ ∈ T, encodeSentence σ = n := Iff.rfl
theorem theoryCodes_encodeSentence_iff {L : Language.{0, 0}} [ComputableLanguage L] (T : L.Theory)
    (σ : L.Sentence) : theoryCodes L T (encodeSentence σ) ↔ σ ∈ T :=
  ⟨fun ⟨_, hτ, heq⟩ ↦ encodeSentence_injective heq ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩

/-! ### 4. Computability of Syntactic Validity -/

section SyntacticValidity

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact Computable.computablePred <|
    (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun _ ↦ by simp
private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical exact Computable.computablePred (hp.decide.comp hf)
private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to₂.of_eq
    fun a b ↦ by
      dsimp; split_ifs with hab
      · exact (max_eq_right hab).symm
      · exact (max_eq_left (Nat.le_of_not_ge hab)).symm
private def optMax (a b : Option ℕ) : Option ℕ := a.bind fun x ↦ b.map (max x)
private lemma primrec₂_optMax : Primrec₂ optMax :=
  (Primrec.option_bind Primrec.fst
    (Primrec.option_map (Primrec.snd.comp Primrec.fst)
      (primrec_max.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
private lemma optMax_eq_some_iff (a b : Option ℕ) (m : ℕ) :
    optMax a b = some m ↔ ∃ x y, a = some x ∧ b = some y ∧ max x y = m := by
  cases a <;> cases b <;> simp [optMax]
private def optMaxFold (f : ℕ → Option ℕ) (l : List ℕ) : Option ℕ :=
  l.foldr (fun x acc ↦ optMax (f x) acc) (some 0)
private lemma optMaxFold_sound (f : ℕ → Option ℕ) (l : List ℕ) (m : ℕ) :
    optMaxFold f l = some m → ∀ x ∈ l, ∃ mx ≤ m, f x = some mx := by
  induction l generalizing m with
  | nil => intro _ _ hx; cases hx
  | cons a s ih =>
    intro h x hx; rw [optMaxFold, List.foldr_cons, optMax_eq_some_iff] at h
    obtain ⟨ma, ms, hfa, hfs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact ⟨ma, le_max_left _ _, hfa⟩
    · obtain ⟨mx, hmx, hfx⟩ := ih ms hfs x hxs; exact ⟨mx, le_trans hmx (le_max_right _ _), hfx⟩
private lemma exists_optMaxFold_le (f : ℕ → Option ℕ) (l : List ℕ) (k : ℕ)
    (hl : ∀ x ∈ l, ∃ mx ≤ k, f x = some mx) : ∃ m ≤ k, optMaxFold f l = some m := by
  induction l with
  | nil => exact ⟨0, Nat.zero_le k, rfl⟩
  | cons a s ih =>
    obtain ⟨ma, hma, hfa⟩ := hl a (List.mem_cons_self ..)
    obtain ⟨ms, hms, hfs⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    refine ⟨max ma ms, max_le hma hms, ?_⟩
    rw [optMaxFold, List.foldr_cons, optMax_eq_some_iff]; exact ⟨ma, ms, hfa, hfs, rfl⟩
private lemma optMaxFold_congr {f g : ℕ → Option ℕ} {l : List ℕ} (h : ∀ x ∈ l, f x = g x) :
    optMaxFold f l = optMaxFold g l := by
  induction l with
  | nil => rfl
  | cons a s ih =>
    change optMax (f a) (optMaxFold f s) = optMax (g a) (optMaxFold g s)
    rw [h a (List.mem_cons_self ..), ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]
private lemma computable_nat_strong_rec {σ : Type*} [Primcodable σ] (f : ℕ → σ)
    {step : List σ → Option σ} (hstep : Computable step)
    (H : ∀ c, step ((List.range c).map f) = some (f c)) : Computable f :=
  (Computable.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ f c) (hstep.comp Computable.snd).to₂
    fun _ c ↦ H c).comp (Computable.const PUnit.unit) Computable.id
private lemma computablePred_optLe {f : ℕ → Option ℕ} (hf : Computable f) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ m, f p.2 = some m ∧ m ≤ p.1 := by
  have hdec : Computable fun p : ℕ × ℕ ↦ ((f p.2).map fun m ↦ decide (m ≤ p.1)).getD false :=
    Computable.option_getD (Computable.option_map (hf.comp Computable.snd)
      (Primrec.nat_le.decide.to_comp.comp Computable.snd
        (Computable.fst.comp Computable.fst)).to₂) (Computable.const false)
  refine (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (((f p.2).map fun m ↦ decide (m ≤ p.1)).getD false) = true)
    (hdec.of_eq fun _ ↦ by simp)).of_eq fun ⟨_, c⟩ ↦ by cases f c <;> simp
private lemma list_getElem?_range_map {α : Type*} (f : ℕ → α) (c x : ℕ) :
    ((List.range c).map f)[x]? = if x < c then some (f x) else none := by
  by_cases hx : x < c
  · simp [hx]
  · simp only [hx, ↓reduceIte,
      List.getElem?_eq_none (show ((List.range c).map f).length ≤ x by simp; omega)]
private def checkSymList (p : ℕ × ℕ → Bool) (body : ℕ) : Option (List ℕ) :=
  let n := body.unpair.1
  let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
  if p (n, body.unpair.2.unpair.1) && decide (l.length = n) then some l else none
private lemma computable_checkSymList {p : ℕ × ℕ → Bool} (hp : Computable p) :
    Computable (checkSymList p) := by
  have hn : Computable fun b : ℕ ↦ b.unpair.1 := Computable.fst.comp Computable.unpair
  have hb2 : Computable fun b : ℕ ↦ b.unpair.2 := Computable.snd.comp Computable.unpair
  have hs := Computable.fst.comp (Computable.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).to_comp.comp
    (Computable.snd.comp (Computable.unpair.comp hb2))
  exact (Computable.cond (Primrec.and.to_comp.comp (hp.comp (hn.pair hs))
      (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hl) hn))
    (Computable.option_some.comp hl) (Computable.const none)).of_eq fun _ ↦ by simp [checkSymList]
private lemma checkSymList_eq_some_iff (p : ℕ × ℕ → Bool) (body : ℕ) (l : List ℕ) :
    checkSymList p body = some l ↔
      p (body.unpair.1, body.unpair.2.unpair.1) = true ∧
      l = Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2 ∧ l.length = body.unpair.1 := by
  simp only [checkSymList, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨hp, hlen⟩, heq⟩ ↦ ⟨hp, heq.symm, heq ▸ hlen⟩,
    fun ⟨hp, heq, hlen⟩ ↦ ⟨⟨hp, heq ▸ hlen⟩, heq.symm⟩⟩

private def syntaxMinBoundAux (isFunc isRel : ℕ × ℕ → Bool) (c : ℕ) : Option ℕ × Option ℕ :=
  let body := c.unpair.2
  let tVal := match c.unpair.1 with
    | 0 => if body % 2 = 1 then some (body / 2 + 1) else none
    | 1 => (checkSymList isFunc body).bind fun l ↦
        optMaxFold (fun x ↦ if _ : x < c then (syntaxMinBoundAux isFunc isRel x).1 else none) l
    | _ => none
  let fVal := match c.unpair.1 with
    | 0 => if body = 0 then some 0 else none
    | 1 => optMax
        (if _ : body.unpair.1 < c then (syntaxMinBoundAux isFunc isRel body.unpair.1).1 else none)
        (if _ : body.unpair.2 < c then (syntaxMinBoundAux isFunc isRel body.unpair.2).1 else none)
    | 2 => (checkSymList isRel body).bind fun l ↦
        optMaxFold (fun x ↦ if _ : x < c then (syntaxMinBoundAux isFunc isRel x).1 else none) l
    | 3 => optMax
        (if _ : body.unpair.1 < c then (syntaxMinBoundAux isFunc isRel body.unpair.1).2 else none)
        (if _ : body.unpair.2 < c then (syntaxMinBoundAux isFunc isRel body.unpair.2).2 else none)
    | 4 => (if _ : body < c then (syntaxMinBoundAux isFunc isRel body).2 else none).map (· - 1)
    | _ => none
  (tVal, fVal)
termination_by c

private lemma computable_syntaxMinBoundAux {isFunc isRel : ℕ × ℕ → Bool}
    (hisFunc : Computable isFunc) (hisRel : Computable isRel) :
    Computable (syntaxMinBoundAux isFunc isRel) := by
  let S := Option ℕ × Option ℕ
  have htag : Computable fun hist : List S ↦ hist.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.list_length)
  have hbody : Computable fun hist : List S ↦ hist.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.list_length)
  have hb1 := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have hgetT : Primrec₂ fun (hist : List S) (i : ℕ) ↦ (hist[i]?).bind Prod.fst :=
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.fst.comp Primrec.snd).to₂).to₂
  have hgetF : Primrec₂ fun (hist : List S) (i : ℕ) ↦ (hist[i]?).bind Prod.snd :=
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.snd.comp Primrec.snd).to₂).to₂
  have hfoldT : Primrec₂ fun (hist : List S) (l : List ℕ) ↦
      optMaxFold (fun x ↦ (hist[x]?).bind Prod.fst) l :=
    (Primrec.list_foldr Primrec.snd (Primrec.const (some 0))
      (primrec₂_optMax.comp
        (hgetT.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have htStep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
    (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp hbody (Computable.const 2))
        (Computable.const 1))
      (Computable.option_some.comp
        (Primrec.succ.to_comp.comp (Primrec.nat_div.to_comp.comp hbody (Computable.const 2))))
      (Computable.const none))
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
      (Computable.option_bind ((computable_checkSymList hisFunc).comp hbody) hfoldT.to_comp)
      (Computable.const none))
  have hfStep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
    (Computable.cond (Primrec.eq.decide.to_comp.comp hbody (Computable.const 0))
      (Computable.const (some 0)) (Computable.const none))
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
      (primrec₂_optMax.to_comp.comp
        (hgetT.to_comp.comp Computable.id hb1) (hgetT.to_comp.comp Computable.id hb2))
      (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 2))
        (Computable.option_bind ((computable_checkSymList hisRel).comp hbody) hfoldT.to_comp)
        (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3))
          (primrec₂_optMax.to_comp.comp
            (hgetF.to_comp.comp Computable.id hb1) (hgetF.to_comp.comp Computable.id hb2))
          (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 4))
            (Computable.option_map (hgetF.to_comp.comp Computable.id hbody)
              (Primrec.pred.to_comp.comp Computable.snd).to₂)
            (Computable.const none)))))
  refine computable_nat_strong_rec _ (Computable.option_some.comp (htStep.pair hfStep)) fun c ↦ ?_
  conv_rhs => rw [syntaxMinBoundAux]
  simp only [Bool.cond_decide, List.length_map, List.length_range, id_eq, Nat.pred_eq_sub_one,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rcases h : c.unpair.1 with _ | _ | _ <;>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte,
        list_getElem?_range_map]
    · cases checkSymList isFunc c.unpair.2 <;> [rfl; exact optMaxFold_congr fun _ _ ↦ by
        split_ifs <;> rfl]
  · rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte,
        list_getElem?_range_map] <;>
      try (split_ifs <;> rfl)
    · cases checkSymList isRel c.unpair.2 <;> [rfl; exact optMaxFold_congr fun _ _ ↦ by
        split_ifs <;> rfl]

private lemma list_ofFn_encodeTerm_eq {L : Language.{0, 0}} [ComputableLanguage L] {k n : ℕ}
    {l : List ℕ} (hlen : l.length = n)
    (hterm : ∀ i : Fin n, ∃ t : L.Term (Empty ⊕ Fin k), encodeTerm t = l[i.val]'(by omega)) :
    ∃ ts : Fin n → L.Term (Empty ⊕ Fin k), (List.ofFn fun i ↦ encodeTerm (ts i)) = l := by
  choose ts hts using hterm
  exact ⟨ts, List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [hts ⟨i, by omega⟩]⟩

private lemma termMinBound_sound {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool} (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p) {c m : ℕ}
    (h : (syntaxMinBoundAux isFunc isRel c).1 = some m) :
    ∀ k, m ≤ k → ∃ t : L.Term (Empty ⊕ Fin k), encodeTerm t = c := by
  induction c using Nat.strong_induction_on generalizing m with
  | ind c ih =>
    rw [syntaxMinBoundAux] at h; dsimp only at h
    rcases htag : c.unpair.1 with _ | _ | _
    · simp only [htag] at h
      by_cases hmod : c.unpair.2 % 2 = 1
      · simp only [hmod, ↓reduceIte, Option.some.injEq] at h; subst h; intro k hmk
        refine ⟨Term.var (.inr ⟨c.unpair.2 / 2, by omega⟩), ?_⟩
        change Nat.pair 0 (2 * (c.unpair.2 / 2) + 1) = c
        rw [show 2 * (c.unpair.2 / 2) + 1 = c.unpair.2 by omega, ← htag, Nat.pair_unpair]
      · simp [hmod] at h
    · simp only [htag, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, hfold⟩ := h; rw [checkSymList_eq_some_iff, hisFunc, funcRange_iff] at hl
      obtain ⟨⟨fn, hfn⟩, hl_eq, hlen⟩ := hl
      have hce : c = funcCode c.unpair.2.unpair.1 (ComputableLanguage.encodeFunc fn)
          (Encodable.encode l) := by
        simp only [funcCode, hfn, hl_eq, Denumerable.encode_ofNat, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      intro k hmk; have hall := optMaxFold_sound _ l m hfold
      obtain ⟨ts, hts⟩ := list_ofFn_encodeTerm_eq (L := L) (k := k) hlen fun i ↦ by
        have hmem : l[i.val]'(by omega) ∈ l := List.getElem_mem _
        have hlt : l[i.val]'(by omega) < c := lt_of_lt_of_eq (lt_funcCode_of_mem hmem) hce.symm
        obtain ⟨mx, hmx, hfx⟩ := hall _ hmem; simp only [hlt, ↓reduceDIte] at hfx
        exact ih _ hlt hfx k (le_trans hmx hmk)
      exact ⟨Term.func fn ts, by rw [encodeTerm_func, hts, ← hce]⟩
    · simp [htag] at h

private lemma termMinBound_complete {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool} (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p)
    {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
    ∃ m ≤ k, (syntaxMinBoundAux isFunc isRel (encodeTerm t)).1 = some m := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · refine ⟨i.val + 1, i.isLt, ?_⟩; rw [syntaxMinBoundAux]
      have hmod : (2 * Encodable.encode i + 1) % 2 = 1 := by omega
      have hdiv : (2 * Encodable.encode i + 1) / 2 = i.val := by
        change (2 * i.val + 1) / 2 = i.val; omega
      simp [encodeTerm_var, varCode, hmod, hdiv]
  | @func n fn ts ih =>
    have hfr : isFunc (n, ComputableLanguage.encodeFunc fn) = true := (hisFunc _).2 ⟨fn, rfl⟩
    let l := List.ofFn fun i ↦ encodeTerm (ts i)
    obtain ⟨m, hmk, hm⟩ := exists_optMaxFold_le
      (fun x ↦ if _ : x < funcCode n (ComputableLanguage.encodeFunc fn) (Encodable.encode l)
        then (syntaxMinBoundAux isFunc isRel x).1 else none) l k fun x hx ↦ by
      have hlt := lt_funcCode_of_mem (n := n) (f := ComputableLanguage.encodeFunc fn) hx
      rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
      obtain ⟨mi, hmi, hti⟩ := ih i; exact ⟨mi, hmi, by simp [hlt, hti]⟩
    refine ⟨m, hmk, ?_⟩; rw [syntaxMinBoundAux]
    simp only [encodeTerm_func, funcCode, checkSymList, Nat.unpair_pair, hfr,
      Denumerable.ofNat_encode, List.length_ofFn, decide_true, Bool.and_true, ↓reduceIte,
      Option.bind_some]; exact hm

private lemma formulaMinBound_sound {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool}
    (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p)
    (hisRel : ∀ p, isRel p = true ↔ relRange L p) {c m : ℕ}
    (h : (syntaxMinBoundAux isFunc isRel c).2 = some m) :
    ∀ k, m ≤ k → ∃ φ : L.BoundedFormula Empty k, encodeBoundedFormula φ = c := by
  induction c using Nat.strong_induction_on generalizing m with
  | ind c ih =>
    rw [syntaxMinBoundAux] at h; dsimp only at h
    rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
    · simp only [htag] at h
      by_cases hb0 : c.unpair.2 = 0
      · exact fun _ _ ↦ ⟨BoundedFormula.falsum,
          (by rw [htag, hb0] : Nat.pair 0 0 = Nat.pair c.unpair.1 c.unpair.2).trans
            (Nat.pair_unpair c)⟩
      · simp [hb0] at h
    · simp only [htag] at h
      have hce : c = equalCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        simp only [equalCode, Nat.pair_unpair]; exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      have hlt₁ := lt_of_lt_of_eq (lt_equalCode_left _ _) hce.symm
      have hlt₂ := lt_of_lt_of_eq (lt_equalCode_right _ _) hce.symm
      simp only [hlt₁, hlt₂, ↓reduceDIte, optMax_eq_some_iff] at h
      obtain ⟨m₁, m₂, ht₁, ht₂, rfl⟩ := h; intro k hmk
      obtain ⟨t₁, ht₁'⟩ := termMinBound_sound hisFunc ht₁ k (le_trans (le_max_left _ _) hmk)
      obtain ⟨t₂, ht₂'⟩ := termMinBound_sound hisFunc ht₂ k (le_trans (le_max_right _ _) hmk)
      exact ⟨BoundedFormula.equal t₁ t₂,
        by simp only [encodeBoundedFormula_equal, ht₁', ht₂', ← hce]⟩
    · simp only [htag, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, hfold⟩ := h; rw [checkSymList_eq_some_iff, hisRel, relRange_iff] at hl
      obtain ⟨⟨R, hR⟩, hl_eq, hlen⟩ := hl
      have hce : c = relCode c.unpair.2.unpair.1 (ComputableLanguage.encodeRel R)
          (Encodable.encode l) := by
        simp only [relCode, hR, hl_eq, Denumerable.encode_ofNat, Nat.pair_unpair]
        exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      intro k hmk; have hall := optMaxFold_sound _ l m hfold
      obtain ⟨ts, hts⟩ := list_ofFn_encodeTerm_eq (L := L) (k := k) hlen fun i ↦ by
        have hmem : l[i.val]'(by omega) ∈ l := List.getElem_mem _
        have hlt : l[i.val]'(by omega) < c := lt_of_lt_of_eq (lt_relCode_of_mem hmem) hce.symm
        obtain ⟨mx, hmx, hfx⟩ := hall _ hmem; simp only [hlt, ↓reduceDIte] at hfx
        exact termMinBound_sound hisFunc hfx k (le_trans hmx hmk)
      exact ⟨BoundedFormula.rel R ts, by rw [encodeBoundedFormula_rel, hts, ← hce]⟩
    · simp only [htag] at h
      have hce : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
        simp only [impCode, Nat.pair_unpair]; exact (Nat.pair_unpair c).symm.trans (by rw [htag])
      have hlt₁ := lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm
      have hlt₂ := lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm
      simp only [hlt₁, hlt₂, ↓reduceDIte, optMax_eq_some_iff] at h
      obtain ⟨m₁, m₂, hf₁, hf₂, rfl⟩ := h; intro k hmk
      obtain ⟨φ₁, hφ₁⟩ := ih _ hlt₁ hf₁ k (le_trans (le_max_left _ _) hmk)
      obtain ⟨φ₂, hφ₂⟩ := ih _ hlt₂ hf₂ k (le_trans (le_max_right _ _) hmk)
      exact ⟨φ₁.imp φ₂, by simp only [encodeBoundedFormula_imp, hφ₁, hφ₂, ← hce]⟩
    · simp only [htag] at h
      have hce : c = allCode c.unpair.2 := (Nat.pair_unpair c).symm.trans (by rw [htag]; rfl)
      have hlt := lt_of_lt_of_eq (lt_allCode _) hce.symm
      simp only [hlt, ↓reduceDIte, Option.map_eq_some_iff] at h
      obtain ⟨m₁, hm₁, rfl⟩ := h; intro k hmk
      obtain ⟨φ, hφ⟩ := ih _ hlt hm₁ (k + 1) (Nat.sub_le_iff_le_add.mp hmk)
      exact ⟨φ.all, by simp only [encodeBoundedFormula_all, hφ, ← hce]⟩
    · simp [htag] at h

private lemma formulaMinBound_complete {L : Language.{0, 0}} [ComputableLanguage L]
    {isFunc isRel : ℕ × ℕ → Bool}
    (hisFunc : ∀ p, isFunc p = true ↔ funcRange L p)
    (hisRel : ∀ p, isRel p = true ↔ relRange L p) {k : ℕ} (φ : L.BoundedFormula Empty k) :
    ∃ m ≤ k, (syntaxMinBoundAux isFunc isRel (encodeBoundedFormula φ)).2 = some m := by
  induction φ with
  | falsum =>
    exact ⟨0, Nat.zero_le _, by rw [syntaxMinBoundAux]; simp [falsumCode]⟩
  | equal t₁ t₂ =>
    obtain ⟨m₁, hm₁, ht₁⟩ := termMinBound_complete (isRel := isRel) hisFunc t₁
    obtain ⟨m₂, hm₂, ht₂⟩ := termMinBound_complete (isRel := isRel) hisFunc t₂
    refine ⟨max m₁ m₂, max_le hm₁ hm₂, ?_⟩
    have hlt₁ : encodeTerm t₁ < Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_equalCode_left _ _
    have hlt₂ : encodeTerm t₂ < Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_equalCode_right _ _
    rw [syntaxMinBoundAux]; simp [equalCode, hlt₁, hlt₂, ht₁, ht₂, optMax]
  | @rel k' n R ts =>
    have hrr : isRel (n, ComputableLanguage.encodeRel R) = true := (hisRel _).2 ⟨R, rfl⟩
    let l := List.ofFn fun i ↦ encodeTerm (ts i)
    obtain ⟨m, hmk, hm⟩ := exists_optMaxFold_le
      (fun x ↦ if _ : x < relCode n (ComputableLanguage.encodeRel R) (Encodable.encode l)
        then (syntaxMinBoundAux isFunc isRel x).1 else none) l k' fun x hx ↦ by
      have hlt := lt_relCode_of_mem (n := n) (r := ComputableLanguage.encodeRel R) hx
      rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
      obtain ⟨mi, hmi, hti⟩ := termMinBound_complete (isRel := isRel) hisFunc (ts i)
      exact ⟨mi, hmi, by simp [hlt, hti]⟩
    refine ⟨m, hmk, ?_⟩; rw [syntaxMinBoundAux]
    simp only [encodeBoundedFormula_rel, relCode, checkSymList, Nat.unpair_pair, hrr,
      Denumerable.ofNat_encode, List.length_ofFn, decide_true, Bool.and_true, ↓reduceIte,
      Option.bind_some]; exact hm
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, hf₁⟩ := ih₁; obtain ⟨m₂, hm₂, hf₂⟩ := ih₂
    refine ⟨max m₁ m₂, max_le hm₁ hm₂, ?_⟩
    have hlt₁ : encodeBoundedFormula φ₁ <
        Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) :=
      lt_impCode_left _ _
    have hlt₂ : encodeBoundedFormula φ₂ <
        Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) :=
      lt_impCode_right _ _
    rw [syntaxMinBoundAux]; simp [impCode, hlt₁, hlt₂, hf₁, hf₂, optMax]
  | all φ ih =>
    obtain ⟨m₁, hm₁, hf₁⟩ := ih
    refine ⟨m₁ - 1, Nat.sub_le_iff_le_add.mpr hm₁, ?_⟩
    have hlt : encodeBoundedFormula φ < Nat.pair 4 (encodeBoundedFormula φ) := lt_allCode _
    rw [syntaxMinBoundAux]; simp [allCode, hlt, hf₁]

/-- Predicate asserting that `c` is the Gödel code of a valid `L`-term with `k` bound variables
and no free variables. -/
def isTermCode (L : Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) : Prop :=
  ∃ t : L.Term (Empty ⊕ Fin k), encodeTerm t = c
theorem isTermCode_def (L : Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) :
    isTermCode L k c = (∃ t : L.Term (Empty ⊕ Fin k), encodeTerm t = c) := rfl
@[simp, grind =]
theorem isTermCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (k c : ℕ) :
    isTermCode L k c ↔ ∃ t : L.Term (Empty ⊕ Fin k), encodeTerm t = c := Iff.rfl

/-- Term syntactic validity is computable over every computable language `L`. -/
theorem computablePred_isTermCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isTermCode L p.1 p.2 := by
  classical
  have hisFunc : ∀ p, decide (funcRange L p) = true ↔ funcRange L p := fun _ ↦ decide_eq_true_iff
  refine (computablePred_optLe (Computable.fst.comp (computable_syntaxMinBoundAux
    (computablePred_funcRange L).decide (computablePred_relRange L).decide))).of_eq fun ⟨k, c⟩ ↦
    ⟨fun ⟨_, hm, hmk⟩ ↦ termMinBound_sound hisFunc hm k hmk,
      fun ⟨t, h⟩ ↦ h ▸ let ⟨m, hmk, hm⟩ := termMinBound_complete hisFunc t; ⟨m, hm, hmk⟩⟩

/-- Predicate asserting that `c` is the Gödel code of a valid `L`-bounded formula with `k` bound
variables and no free variables. -/
def isBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) : Prop :=
  ∃ φ : L.BoundedFormula Empty k, encodeBoundedFormula φ = c
theorem isBoundedFormulaCode_def (L : Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) :
    isBoundedFormulaCode L k c =
      (∃ φ : L.BoundedFormula Empty k, encodeBoundedFormula φ = c) := rfl
@[simp, grind =]
theorem isBoundedFormulaCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (k c : ℕ) :
    isBoundedFormulaCode L k c ↔ ∃ φ : L.BoundedFormula Empty k, encodeBoundedFormula φ = c :=
  Iff.rfl

/-- Bounded-formula syntactic validity is computable over every computable language `L`. -/
theorem computablePred_isBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isBoundedFormulaCode L p.1 p.2 := by
  classical
  have hisFunc : ∀ p, decide (funcRange L p) = true ↔ funcRange L p := fun _ ↦ decide_eq_true_iff
  have hisRel : ∀ p, decide (relRange L p) = true ↔ relRange L p := fun _ ↦ decide_eq_true_iff
  refine (computablePred_optLe (Computable.snd.comp (computable_syntaxMinBoundAux
    (computablePred_funcRange L).decide (computablePred_relRange L).decide))).of_eq fun ⟨k, c⟩ ↦
    ⟨fun ⟨_, hm, hmk⟩ ↦ formulaMinBound_sound hisFunc hisRel hm k hmk,
      fun ⟨φ, h⟩ ↦ h ▸ let ⟨m, hmk, hm⟩ := formulaMinBound_complete hisFunc hisRel φ;
        ⟨m, hm, hmk⟩⟩

/-- Predicate asserting that `c` is the Gödel code of a valid `L`-sentence. -/
def isSentenceCode (L : Language.{0, 0}) [ComputableLanguage L] (c : ℕ) : Prop :=
  ∃ σ : L.Sentence, encodeSentence σ = c
theorem isSentenceCode_def (L : Language.{0, 0}) [ComputableLanguage L] (c : ℕ) :
    isSentenceCode L c = (∃ σ : L.Sentence, encodeSentence σ = c) := rfl
@[simp, grind =]
theorem isSentenceCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (c : ℕ) :
    isSentenceCode L c ↔ ∃ σ : L.Sentence, encodeSentence σ = c := Iff.rfl

/-- Sentence syntactic validity is computable over every computable language `L`. -/
theorem computablePred_isSentenceCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (isSentenceCode L) :=
  (computablePred_comp (computablePred_isBoundedFormulaCode L)
    ((Computable.const 0).pair Computable.id)).of_eq fun _ ↦ Iff.rfl

end SyntacticValidity

/-! ### 5. Decidability, Essential Undecidability, and Hereditary Undecidability -/

namespace Theory

section DeductiveClosure

variable {L : Language}

/-- A first-order theory `T` is *deductively closed* if it contains every sentence it entails. -/
def IsDeductivelyClosed (T : L.Theory) : Prop := ∀ σ : L.Sentence, T ⊨ᵇ σ → σ ∈ T
theorem isDeductivelyClosed_def (T : L.Theory) :
    T.IsDeductivelyClosed = (∀ σ : L.Sentence, T ⊨ᵇ σ → σ ∈ T) := rfl
@[simp, grind =]
theorem isDeductivelyClosed_iff (T : L.Theory) :
    T.IsDeductivelyClosed ↔ ∀ σ : L.Sentence, T ⊨ᵇ σ → σ ∈ T := Iff.rfl
/-- In a deductively closed theory `T`, semantic entailment coincides with membership. -/
theorem IsDeductivelyClosed.models_iff_mem {T : L.Theory} (hT : T.IsDeductivelyClosed)
    (σ : L.Sentence) : T ⊨ᵇ σ ↔ σ ∈ T := ⟨hT σ, models_sentence_of_mem⟩
/-- The complete theory of any nonempty `L`-structure is deductively closed. -/
theorem completeTheory_isDeductivelyClosed (M : Type*) [Nonempty M] [L.Structure M] :
    (L.completeTheory M).IsDeductivelyClosed :=
  fun _ hσ ↦ Language.mem_completeTheory.mpr (hσ.realize_sentence M)

/-- Deduction theorem for a finite extension by a list of sentences. -/
theorem models_union_finset_iff (T : L.Theory) (F : Finset L.Sentence)
    (l : List L.Sentence) (hl : ∀ ψ, ψ ∈ l ↔ ψ ∈ F) (σ : L.Sentence) :
    (T ∪ (F : L.Theory)) ⊨ᵇ σ ↔ T ⊨ᵇ l.foldr BoundedFormula.imp σ := by
  rw [models_sentence_iff, models_sentence_iff]
  constructor
  · intro h M
    change BoundedFormula.Realize (l.foldr BoundedFormula.imp σ) default default
    rw [BoundedFormula.realize_foldr_imp]; intro hmem
    have hMF : M ⊨ (F : L.Theory) := (model_iff (F : L.Theory)).2 fun ψ hψ ↦ hmem ψ ((hl ψ).2 hψ)
    have hMUF : M ⊨ T ∪ (F : L.Theory) := Model.union M.is_model hMF
    exact h (ModelType.of (T ∪ (F : L.Theory)) M)
  · intro h M
    have hMT : M ⊨ T := Model.mono M.is_model Set.subset_union_left
    have hM' := h (ModelType.of T M)
    change BoundedFormula.Realize (l.foldr BoundedFormula.imp σ) default default at hM'
    rw [BoundedFormula.realize_foldr_imp] at hM'
    exact hM' fun ψ hψ ↦ M.is_model.realize_of_mem _ (Set.subset_union_right ((hl ψ).1 hψ))

end DeductiveClosure

section Decidability

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- The predicate of Gödel codes of semantic consequences of a theory `T`. -/
def consequenceCodes (T : L.Theory) : ℕ → Prop :=
  fun n ↦ ∃ σ : L.Sentence, T ⊨ᵇ σ ∧ encodeSentence σ = n
theorem consequenceCodes_def (T : L.Theory) :
    T.consequenceCodes = fun n ↦ ∃ σ : L.Sentence, T ⊨ᵇ σ ∧ encodeSentence σ = n := rfl
@[simp, grind =]
theorem consequenceCodes_iff (T : L.Theory) (n : ℕ) :
    T.consequenceCodes n ↔ ∃ σ : L.Sentence, T ⊨ᵇ σ ∧ encodeSentence σ = n := Iff.rfl
theorem consequenceCodes_encodeSentence_iff (T : L.Theory) (σ : L.Sentence) :
    T.consequenceCodes (encodeSentence σ) ↔ T ⊨ᵇ σ :=
  ⟨fun ⟨_, hτ, heq⟩ ↦ encodeSentence_injective heq ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
/-- For a deductively closed theory `T`, `T.consequenceCodes` equals `theoryCodes L T`. -/
theorem IsDeductivelyClosed.consequenceCodes_eq_theoryCodes {T : L.Theory}
    (hT : T.IsDeductivelyClosed) : T.consequenceCodes = theoryCodes L T :=
  funext fun _ ↦ propext (exists_congr fun σ ↦ and_congr_left fun _ ↦ hT.models_iff_mem σ)

/-- A theory `T` is *decidable* if its consequence-code predicate is computable. -/
def IsDecidable (T : L.Theory) : Prop := ComputablePred T.consequenceCodes
theorem isDecidable_def (T : L.Theory) : T.IsDecidable = ComputablePred T.consequenceCodes := rfl
@[simp, grind =]
theorem isDecidable_iff (T : L.Theory) : T.IsDecidable ↔ ComputablePred T.consequenceCodes :=
  Iff.rfl
/-- For a deductively closed theory `T`, decidability equals computability of `theoryCodes L T`. -/
theorem IsDeductivelyClosed.isDecidable_iff {T : L.Theory} (hT : T.IsDeductivelyClosed) :
    T.IsDecidable ↔ ComputablePred (theoryCodes L T) := by
  rw [Theory.isDecidable_iff, hT.consequenceCodes_eq_theoryCodes]

/-- A theory `T` is *computably enumerable* (RE) if `theoryCodes L T` is `REPred`. -/
def IsRE (T : L.Theory) : Prop := REPred (theoryCodes L T)
theorem isRE_def (T : L.Theory) : T.IsRE = REPred (theoryCodes L T) := rfl
@[simp, grind =]
theorem isRE_iff (T : L.Theory) : T.IsRE ↔ REPred (theoryCodes L T) := Iff.rfl
/-- Every deductively closed decidable theory is computably enumerable. -/
theorem IsDecidable.isRE_of_isDeductivelyClosed {T : L.Theory}
    (hcl : T.IsDeductivelyClosed) (hdec : T.IsDecidable) : T.IsRE :=
  (hcl.isDecidable_iff.1 hdec).to_re

/-- A theory `T` is *undecidable* if it is not decidable. -/
def IsUndecidable (T : L.Theory) : Prop := ¬ T.IsDecidable
theorem isUndecidable_def (T : L.Theory) : T.IsUndecidable = ¬ T.IsDecidable := rfl
@[simp, grind =]
theorem isUndecidable_iff (T : L.Theory) : T.IsUndecidable ↔ ¬ T.IsDecidable := Iff.rfl

/-- A theory `T` is *essentially undecidable* if it is satisfiable and every satisfiable extension
`T' ⊇ T` in the same language is undecidable. -/
def IsEssentiallyUndecidable (T : L.Theory) : Prop :=
  T.IsSatisfiable ∧ ∀ T' : L.Theory, T ⊆ T' → T'.IsSatisfiable → T'.IsUndecidable
theorem isEssentiallyUndecidable_def (T : L.Theory) :
    T.IsEssentiallyUndecidable =
      (T.IsSatisfiable ∧ ∀ T' : L.Theory, T ⊆ T' → T'.IsSatisfiable → T'.IsUndecidable) := rfl
@[simp, grind =]
theorem isEssentiallyUndecidable_iff (T : L.Theory) :
    T.IsEssentiallyUndecidable ↔
      T.IsSatisfiable ∧ ∀ T' : L.Theory, T ⊆ T' → T'.IsSatisfiable → T'.IsUndecidable := Iff.rfl
/-- An essentially undecidable theory is undecidable. -/
theorem IsEssentiallyUndecidable.isUndecidable {T : L.Theory} (hT : T.IsEssentiallyUndecidable) :
    T.IsUndecidable := hT.2 T Set.Subset.rfl hT.1
/-- Essential undecidability is preserved by satisfiable extensions. -/
theorem IsEssentiallyUndecidable.mono_of_isSatisfiable {T T' : L.Theory}
    (hT : T.IsEssentiallyUndecidable) (hsub : T ⊆ T') (hsat : T'.IsSatisfiable) :
    T'.IsEssentiallyUndecidable :=
  ⟨hsat, fun T'' hsub' hsat' ↦ hT.2 T'' (hsub.trans hsub') hsat'⟩

/-- A theory `T` is *hereditarily undecidable* if every subtheory `T' ⊆ T` is undecidable. -/
def IsHereditarilyUndecidable (T : L.Theory) : Prop := ∀ T' : L.Theory, T' ⊆ T → T'.IsUndecidable
theorem isHereditarilyUndecidable_def (T : L.Theory) :
    T.IsHereditarilyUndecidable = (∀ T' : L.Theory, T' ⊆ T → T'.IsUndecidable) := rfl
@[simp, grind =]
theorem isHereditarilyUndecidable_iff (T : L.Theory) :
    T.IsHereditarilyUndecidable ↔ ∀ T' : L.Theory, T' ⊆ T → T'.IsUndecidable := Iff.rfl
/-- A hereditarily undecidable theory is undecidable. -/
theorem IsHereditarilyUndecidable.isUndecidable {T : L.Theory} (hT : T.IsHereditarilyUndecidable) :
    T.IsUndecidable := hT T Set.Subset.rfl
/-- Hereditary undecidability is inherited by subtheories. -/
theorem IsHereditarilyUndecidable.anti {T T' : L.Theory}
    (hT : T.IsHereditarilyUndecidable) (hsub : T' ⊆ T) : T'.IsHereditarilyUndecidable :=
  fun T'' hsub' ↦ hT T'' (hsub'.trans hsub)

/-- Semantic equivalence preserves decidability. -/
theorem isDecidable_congr {T₁ T₂ : L.Theory} (h : ∀ σ : L.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ σ) :
    T₁.IsDecidable ↔ T₂.IsDecidable := by
  have heq : T₁.consequenceCodes = T₂.consequenceCodes :=
    funext fun _ ↦ propext (exists_congr fun σ ↦ and_congr_left fun _ ↦ h σ)
  rw [isDecidable_iff, isDecidable_iff, heq]
/-- Semantic equivalence preserves undecidability. -/
theorem isUndecidable_congr {T₁ T₂ : L.Theory} (h : ∀ σ : L.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ σ) :
    T₁.IsUndecidable ↔ T₂.IsUndecidable := not_congr (isDecidable_congr h)
/-- Every unsatisfiable (inconsistent) theory is decidable. -/
theorem isDecidable_of_not_isSatisfiable {T : L.Theory} (hT : ¬ T.IsSatisfiable) :
    T.IsDecidable :=
  (computablePred_isSentenceCode L).of_eq fun _ ↦ exists_congr fun σ ↦ by
    have hmod : T ⊨ᵇ σ := models_sentence_iff.2 fun M ↦ False.elim (hT ⟨M⟩)
    simp [hmod]
/-- Every undecidable theory is satisfiable. -/
theorem IsUndecidable.isSatisfiable {T : L.Theory} (hT : T.IsUndecidable) : T.IsSatisfiable :=
  Classical.byContradiction fun h ↦ hT (isDecidable_of_not_isSatisfiable h)
/-- Every hereditarily undecidable theory is satisfiable. -/
theorem IsHereditarilyUndecidable.isSatisfiable {T : L.Theory} (hT : T.IsHereditarilyUndecidable) :
    T.IsSatisfiable := hT.isUndecidable.isSatisfiable

/-- Many-one computable reduction transfers decidability backwards along sentence translations. -/
theorem isDecidable_of_computable_reduction {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (f : L₁.Sentence → L₂.Sentence)
    (hf : ∃ g : ℕ → ℕ, Computable g ∧ ∀ σ : L₁.Sentence,
      g (encodeSentence σ) = encodeSentence (f σ))
    (hred : ∀ σ : L₁.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ f σ) (hT₂ : T₂.IsDecidable) : T₁.IsDecidable := by
  obtain ⟨g, hg, hgf⟩ := hf
  refine (computablePred_and (computablePred_isSentenceCode L₁)
    (computablePred_comp hT₂ hg)).of_eq fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, rfl⟩, ⟨τ, hτ, heq⟩⟩
    rw [hgf σ] at heq
    exact ⟨σ, (hred σ).2 ((encodeSentence_injective heq) ▸ hτ), rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, rfl⟩, ⟨f σ, (hred σ).1 hσ, (hgf σ).symm⟩⟩

/-- Many-one computable reduction transfers undecidability forwards along sentence translations. -/
theorem isUndecidable_of_computable_reduction {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (f : L₁.Sentence → L₂.Sentence)
    (hf : ∃ g : ℕ → ℕ, Computable g ∧ ∀ σ : L₁.Sentence,
      g (encodeSentence σ) = encodeSentence (f σ))
    (hred : ∀ σ : L₁.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ f σ) (hT₁ : T₁.IsUndecidable) :
    T₂.IsUndecidable := fun hT₂ ↦ hT₁ (isDecidable_of_computable_reduction f hf hred hT₂)

private lemma computable_foldr_impCode (cs : List ℕ) : Computable fun c ↦ cs.foldr impCode c := by
  induction cs with
  | nil => exact Computable.id
  | cons a _ ih => exact primrec₂_impCode.to_comp.comp (Computable.const a) ih

/-- Adding finitely many axioms to a decidable theory preserves decidability. -/
theorem IsDecidable.union_finite {T F : L.Theory} (hT : T.IsDecidable) (hF : F.Finite) :
    (T ∪ F).IsDecidable := by
  classical
  let s : Finset L.Sentence := hF.toFinset
  rw [← hF.coe_toFinset]
  exact isDecidable_of_computable_reduction
    (f := fun σ ↦ s.toList.foldr BoundedFormula.imp σ)
    ⟨fun c ↦ (s.toList.map encodeSentence).foldr impCode c,
      computable_foldr_impCode _, fun σ ↦ (encodeSentence_foldr_imp s.toList σ).symm⟩
    (fun σ ↦ models_union_finset_iff T s s.toList (fun _ ↦ Finset.mem_toList) σ) hT

/-- **Tarski's Finite-Subtheory Criterion**: if a satisfiable theory `T` contains a finite
essentially undecidable subtheory `T₀ ⊆ T`, then `T` is hereditarily undecidable. -/
theorem isHereditarilyUndecidable_of_finite_essentiallyUndecidable {T T₀ : L.Theory}
    (hT : T.IsSatisfiable) (hsub : T₀ ⊆ T) (hfin : T₀.Finite)
    (hess : T₀.IsEssentiallyUndecidable) : T.IsHereditarilyUndecidable := fun T' hT' hdec ↦
  hess.2 (T' ∪ T₀) Set.subset_union_right (hT.mono (Set.union_subset hT' hsub))
    (hdec.union_finite hfin)

/-- **Ershov–Lavrov Criterion**: every finitely axiomatizable undecidable theory is hereditarily
undecidable. -/
theorem isHereditarilyUndecidable_of_finite_axiomatization {T F : L.Theory}
    (hfin : F.Finite) (heq : ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ F ⊨ᵇ σ) (hund : T.IsUndecidable) :
    T.IsHereditarilyUndecidable := fun T' hT' hdec ↦ by
  have hequiv : ∀ σ : L.Sentence, (T' ∪ F) ⊨ᵇ σ ↔ T ⊨ᵇ σ := fun σ ↦
    ⟨fun h ↦ models_sentence_iff.2 fun M ↦ by
      have hMT' : M ⊨ T' := Model.mono M.is_model hT'
      have hMF : M ⊨ F := (model_iff F).2 fun ψ hψ ↦
        ((heq ψ).2 (models_sentence_of_mem hψ)).realize_sentence M
      have hMUF : M ⊨ T' ∪ F := Model.union hMT' hMF
      exact h.realize_sentence M,
    fun h ↦ models_sentence_iff.2 fun M ↦ by
      have hMF : M ⊨ F := Model.mono M.is_model Set.subset_union_right
      exact ((heq σ).1 h).realize_sentence M⟩
  exact hund ((isDecidable_congr hequiv).1 (hdec.union_finite hfin))

/-- Every finite undecidable theory is hereditarily undecidable. -/
theorem isHereditarilyUndecidable_of_finite {T : L.Theory}
    (hfin : T.Finite) (hund : T.IsUndecidable) : T.IsHereditarilyUndecidable :=
  isHereditarilyUndecidable_of_finite_axiomatization hfin (fun _ ↦ Iff.rfl) hund

end Decidability

end Theory

/-! ### 6. Standard Instances of `ComputableLanguage` -/

section StandardInstances

private lemma computablePred_mem_pairList (l : List (ℕ × ℕ)) :
    ComputablePred fun p : ℕ × ℕ ↦ p ∈ l := by
  have hmem : Primrec fun p : ℕ × ℕ ↦ l.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const l) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      (l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true) ↔ p ∈ l' := by
    intro l' p; induction l' with | nil => simp | cons _ _ ih => simp [ih]
  exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (l.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff l)

private lemma computablePred_finiteRange (F : ℕ → Type) (enc : ∀ n, F n → ℕ)
    (l : List (Σ n, F n)) (hl : ∀ n (x : F n), ⟨n, x⟩ ∈ l) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F p.1, enc p.1 x = p.2 := by
  refine (computablePred_mem_pairList (l.map fun s ↦ (s.1, enc s.1 s.2))).of_eq fun p ↦ ?_
  rcases p with ⟨n, c⟩
  simp only [List.mem_map, Prod.mk.injEq, Sigma.exists]
  exact ⟨fun ⟨_, x, _, h1, h2⟩ ↦ by subst h1; exact ⟨x, h2⟩, fun ⟨x, hx⟩ ↦ ⟨n, x, hl n x, rfl, hx⟩⟩

@[instance_reducible]
private def ofFiniteLists (L : Language.{0, 0})
    (ef : ∀ n, L.Functions n → ℕ) (hef : ∀ n, Function.Injective (ef n))
    (lf : List (Σ n, L.Functions n)) (hlf : ∀ n (f : L.Functions n), ⟨n, f⟩ ∈ lf)
    (er : ∀ n, L.Relations n → ℕ) (her : ∀ n, Function.Injective (er n))
    (lr : List (Σ n, L.Relations n)) (hlr : ∀ n (r : L.Relations n), ⟨n, r⟩ ∈ lr) :
    ComputableLanguage L where
  encodeFunc {n} := ef n
  encodeFunc_injective {n} := hef n
  encodeRel {n} := er n
  encodeRel_injective {n} := her n
  computablePred_funcRange := computablePred_finiteRange L.Functions ef lf hlf
  computablePred_relRange := computablePred_finiteRange L.Relations er lr hlr

/-- `Language.empty` is a computable language. -/
@[no_expose]
instance instComputableLanguageEmpty : ComputableLanguage Language.empty :=
  ofFiniteLists Language.empty (fun _ ↦ Empty.elim) (fun _ f ↦ f.elim) [] (fun _ f ↦ f.elim)
    (fun _ ↦ Empty.elim) (fun _ r ↦ r.elim) [] (fun _ r ↦ r.elim)
/-- `Language.order` is a computable language. -/
@[no_expose]
instance instComputableLanguageOrder : ComputableLanguage Language.order :=
  ofFiniteLists Language.order (fun _ ↦ Empty.elim) (fun _ f ↦ f.elim) [] (fun _ f ↦ f.elim)
    (fun _ r ↦ match r with | .le => 0) (fun _ r₁ r₂ _ ↦ by cases r₁; cases r₂; rfl)
    [⟨2, .le⟩] (fun _ r ↦ by cases r; simp)
/-- `Language.ring` is a computable language. -/
@[no_expose]
instance instComputableLanguageRing : ComputableLanguage Language.ring :=
  ofFiniteLists Language.ring
    (fun _ f ↦ match f with | .zero => 0 | .one => 1 | .neg => 2 | .add => 3 | .mul => 4)
    (fun _ f₁ f₂ h ↦ by cases f₁ <;> cases f₂ <;> first | rfl | cases h)
    [⟨0, .zero⟩, ⟨0, .one⟩, ⟨1, .neg⟩, ⟨2, .add⟩, ⟨2, .mul⟩] (fun _ f ↦ by cases f <;> simp)
    (fun _ ↦ Empty.elim) (fun _ r ↦ r.elim) [] (fun _ r ↦ r.elim)
/-- `Language.semiring` is a computable language. -/
@[no_expose]
instance instComputableLanguageSemiring : ComputableLanguage Language.semiring :=
  ofFiniteLists Language.semiring
    (fun _ f ↦ match f with | .zero => 0 | .one => 1 | .add => 2 | .mul => 3)
    (fun _ f₁ f₂ h ↦ by cases f₁ <;> cases f₂ <;> first | rfl | cases h)
    [⟨0, .zero⟩, ⟨0, .one⟩, ⟨2, .add⟩, ⟨2, .mul⟩] (fun _ f ↦ by cases f <;> simp)
    (fun _ ↦ Empty.elim) (fun _ r ↦ r.elim) [] (fun _ r ↦ r.elim)
/-- `Language.group` is a computable language. -/
@[no_expose]
instance instComputableLanguageGroup : ComputableLanguage Language.group :=
  ofFiniteLists Language.group
    (fun _ f ↦ match f with | .one => 0 | .inv => 1 | .mul => 2)
    (fun _ f₁ f₂ _ ↦ by cases f₁ <;> cases f₂ <;> rfl)
    [⟨0, .one⟩, ⟨1, .inv⟩, ⟨2, .mul⟩] (fun _ f ↦ by cases f <;> simp)
    (fun _ ↦ Empty.elim) (fun _ r ↦ r.elim) [] (fun _ r ↦ r.elim)

private def sumEnc {F₁ F₂ : ℕ → Type} (e₁ : ∀ n, F₁ n → ℕ) (e₂ : ∀ n, F₂ n → ℕ)
    (n : ℕ) : F₁ n ⊕ F₂ n → ℕ
  | .inl x => 2 * e₁ n x
  | .inr x => 2 * e₂ n x + 1
private lemma sumEnc_injective {F₁ F₂ : ℕ → Type} {e₁ : ∀ n, F₁ n → ℕ} {e₂ : ∀ n, F₂ n → ℕ}
    (h₁ : ∀ n, Function.Injective (e₁ n)) (h₂ : ∀ n, Function.Injective (e₂ n)) (n : ℕ) :
    Function.Injective (sumEnc e₁ e₂ n) := fun x y h ↦ by
  rcases x with x | x <;> rcases y with y | y <;> dsimp [sumEnc] at h
  · exact congrArg Sum.inl (h₁ n (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (h₂ n (by omega))
private lemma computablePred_sumEncRange (F₁ F₂ : ℕ → Type) (e₁ : ∀ n, F₁ n → ℕ)
    (e₂ : ∀ n, F₂ n → ℕ)
    (h₁ : ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F₁ p.1, e₁ p.1 x = p.2)
    (h₂ : ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F₂ p.1, e₂ p.1 x = p.2) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F₁ p.1 ⊕ F₂ p.1, sumEnc e₁ e₂ p.1 x = p.2 := by
  classical
  have hdiv : Computable fun p : ℕ × ℕ ↦ (p.1, p.2 / 2) :=
    Computable.fst.pair (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))
  have hmod := Primrec.nat_mod.to_comp.comp (Computable.snd (α := ℕ) (β := ℕ)) (Computable.const 2)
  have hpred : ComputablePred fun p : ℕ × ℕ ↦
      (p.2 % 2 = 0 ∧ ∃ x : F₁ p.1, e₁ p.1 x = p.2 / 2) ∨
      (p.2 % 2 = 1 ∧ ∃ x : F₂ p.1, e₂ p.1 x = p.2 / 2) :=
    Computable.computablePred <| (Primrec.or.to_comp.comp
      (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp hmod (Computable.const 0))
        (h₁.decide.comp hdiv))
      (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp hmod (Computable.const 1))
        (h₂.decide.comp hdiv))).of_eq fun _ ↦ by simp
  refine hpred.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
  · rintro (⟨h0, x, hx⟩ | ⟨h1, x, hx⟩)
    · exact ⟨.inl x, by dsimp [sumEnc] at hx ⊢; omega⟩
    · exact ⟨.inr x, by dsimp [sumEnc] at hx ⊢; omega⟩
  · rintro ⟨x | x, hx⟩ <;> dsimp [sumEnc] at hx ⊢
    · exact Or.inl ⟨by omega, x, by omega⟩
    · exact Or.inr ⟨by omega, x, by omega⟩

/-- The disjoint sum `L₁.sum L₂` of two computable languages is computable. -/
@[no_expose]
instance instComputableLanguageSum (L₁ L₂ : Language.{0, 0})
    [ComputableLanguage L₁] [ComputableLanguage L₂] : ComputableLanguage (L₁.sum L₂) where
  encodeFunc {n} :=
    sumEnc (@ComputableLanguage.encodeFunc L₁ _) (@ComputableLanguage.encodeFunc L₂ _) n
  encodeFunc_injective {n} := sumEnc_injective
    (@ComputableLanguage.encodeFunc_injective L₁ _)
    (@ComputableLanguage.encodeFunc_injective L₂ _) n
  encodeRel {n} :=
    sumEnc (@ComputableLanguage.encodeRel L₁ _) (@ComputableLanguage.encodeRel L₂ _) n
  encodeRel_injective {n} := sumEnc_injective
    (@ComputableLanguage.encodeRel_injective L₁ _)
    (@ComputableLanguage.encodeRel_injective L₂ _) n
  computablePred_funcRange := computablePred_sumEncRange L₁.Functions L₂.Functions
    (@ComputableLanguage.encodeFunc L₁ _) (@ComputableLanguage.encodeFunc L₂ _)
    ComputableLanguage.computablePred_funcRange ComputableLanguage.computablePred_funcRange
  computablePred_relRange := computablePred_sumEncRange L₁.Relations L₂.Relations
    (@ComputableLanguage.encodeRel L₁ _) (@ComputableLanguage.encodeRel L₂ _)
    ComputableLanguage.computablePred_relRange ComputableLanguage.computablePred_relRange

/-- `Language.arithmetic` (`Language.semiring.sum Language.order`) is a computable language. -/
instance instComputableLanguageArithmetic : ComputableLanguage Language.arithmetic :=
  instComputableLanguageSum Language.semiring Language.order

/-- The constant language `Language.constantsOn α` is computable for every `Primcodable α`. -/
@[no_expose]
instance instComputableLanguageConstantsOn (α : Type) [Primcodable α] :
    ComputableLanguage (Language.constantsOn α) where
  encodeFunc {n} f := match n, f with | 0, a => Encodable.encode (α := α) a | _ + 1, e => e.elim
  encodeFunc_injective := fun {n} f₁ _ h ↦ by
    cases n with
    | zero => exact Encodable.encode_injective (α := α) h
    | succ _ => exact f₁.elim
  encodeRel r := r.elim
  encodeRel_injective := fun {_} r₁ _ _ ↦ r₁.elim
  computablePred_funcRange := by
    have hrange : Computable fun c : ℕ ↦
        ((Encodable.decode (α := α) c).map fun a ↦ decide (Encodable.encode a = c)).getD false :=
      Computable.option_getD (Computable.option_map (Primrec.decode (α := α)).to_comp
        (Primrec.eq.decide.to_comp.comp (Primrec.encode.to_comp.comp Computable.snd)
          Computable.fst).to₂) (Computable.const false)
    have hpred := computablePred_and
      (Computable.computablePred (Primrec.eq.decide.to_comp.comp Computable.fst
        (Computable.const 0)))
      (Computable.computablePred (p := fun p : ℕ × ℕ ↦
        (((Encodable.decode (α := α) p.2).map fun a ↦
          decide (Encodable.encode a = p.2)).getD false) = true)
        ((hrange.comp Computable.snd).of_eq fun _ ↦ by simp))
    refine hpred.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro ⟨rfl, hdec⟩
      cases hd : Encodable.decode (α := α) c with
      | none => simp [hd] at hdec
      | some a =>
        simp only [hd, Option.map_some, Option.getD_some, decide_eq_true_eq] at hdec
        exact ⟨a, hdec⟩
    · rintro ⟨f, hf⟩
      cases n with
      | zero =>
        refine ⟨rfl, ?_⟩
        have hf' : Encodable.encode (α := α) f = c := hf
        rw [← hf', Encodable.encodek (α := α) f]; exact decide_eq_true rfl
      | succ _ => exact f.elim
  computablePred_relRange := computablePred_finiteRange (Language.constantsOn α).Relations
    (fun _ ↦ Empty.elim) [] fun _ r ↦ r.elim

/-- Expanding a computable language `L` by constants indexed by any `Primcodable` type `α` (in
particular `Fin k` or `ℕ`) yields a computable language `L.withConstants α`. -/
instance instComputableLanguageWithConstants (L : Language.{0, 0}) [ComputableLanguage L]
    (α : Type) [Primcodable α] : ComputableLanguage (L.withConstants α) :=
  instComputableLanguageSum L (Language.constantsOn α)

/-- Any finite first-order language `L` admits a `ComputableLanguage` structure (marked
`@[no_expose, instance_reducible]` rather than a global `instance` to avoid diamonds with canonical
explicit instances). -/
@[no_expose, instance_reducible]
noncomputable def ComputableLanguage.ofFinite (L : Language.{0, 0})
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    ComputableLanguage L := by
  classical
  let _ := Fintype.ofFinite (Σ n, L.Functions n); let _ := Fintype.ofFinite (Σ n, L.Relations n)
  let eF := Fintype.equivFin (Σ n, L.Functions n); let eR := Fintype.equivFin (Σ n, L.Relations n)
  exact ofFiniteLists L (fun n f ↦ (eF ⟨n, f⟩).val)
    (fun _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eF.injective (Fin.ext h))).2)
    (Finset.univ : Finset (Σ n, L.Functions n)).toList (fun _ _ ↦ by simp)
    (fun n r ↦ (eR ⟨n, r⟩).val)
    (fun _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eR.injective (Fin.ext h))).2)
    (Finset.univ : Finset (Σ n, L.Relations n)).toList (fun _ _ ↦ by simp)

end StandardInstances

/-! ### 7. Non-Vacuity and Separation Witnesses -/

namespace Theory

/-- The empty theory is not deductively closed (it entails `⊤` without containing `⊤`). -/
theorem not_isDeductivelyClosed_empty (L : Language) :
    ¬ (∅ : L.Theory).IsDeductivelyClosed := fun h ↦
  Set.notMem_empty _ (h ⊤ (models_sentence_iff.2 fun _ ↦ by
    simp [Sentence.Realize, Formula.Realize]))

/-- The inconsistent singleton theory `{⊥}` is decidable over every computable language `L`. -/
theorem isDecidable_singleton_bot (L : Language.{0, 0}) [ComputableLanguage L] :
    ({⊥} : L.Theory).IsDecidable :=
  isDecidable_of_not_isSatisfiable fun ⟨M⟩ ↦ M.is_model.realize_of_mem ⊥ (Set.mem_singleton _)

private def evalPUnit (c : ℕ) : Bool :=
  match c.unpair.1 with
  | 0 => false
  | 1 => true
  | 3 => (!(if _ : c.unpair.2.unpair.1 < c then evalPUnit c.unpair.2.unpair.1 else false)) ||
      (if _ : c.unpair.2.unpair.2 < c then evalPUnit c.unpair.2.unpair.2 else false)
  | 4 => if _ : c.unpair.2 < c then evalPUnit c.unpair.2 else false
  | _ => false
termination_by c

private lemma computable_evalPUnit : Computable evalPUnit := by
  have htag : Computable fun hist : List Bool ↦ hist.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.list_length)
  have hbody : Computable fun hist : List Bool ↦ hist.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.list_length)
  have hget (idx : List Bool → ℕ) (hidx : Computable idx) :
      Computable fun hist : List Bool ↦ (hist[idx hist]?).getD false :=
    Computable.option_getD (Computable.list_getElem?.comp Computable.id hidx)
      (Computable.const false)
  have hstep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
    (Computable.const (some false))
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
      (Computable.const (some true))
      (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3))
        (Computable.option_some.comp (Primrec.or.to_comp.comp
          (Primrec.not.to_comp.comp (hget _ (Computable.fst.comp (Computable.unpair.comp hbody))))
          (hget _ (Computable.snd.comp (Computable.unpair.comp hbody)))))
        (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 4))
          (Computable.option_some.comp (hget _ hbody)) (Computable.const (some false)))))
  refine computable_nat_strong_rec _ hstep fun c ↦ ?_
  conv_rhs => rw [evalPUnit]
  simp only [Bool.cond_decide, List.length_map, List.length_range, list_getElem?_range_map]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte] <;>
    split_ifs <;> rfl

private lemma evalPUnit_encodeBoundedFormula {k : ℕ}
    (φ : Language.empty.BoundedFormula Empty k) (xs : Fin k → PUnit.{1}) :
    evalPUnit (encodeBoundedFormula φ) = true ↔
      @BoundedFormula.Realize Language.empty PUnit.{1} Language.emptyStructure Empty k φ
        Empty.elim xs := by
  induction φ with
  | falsum => rw [evalPUnit]; simp [encodeBoundedFormula_falsum, falsumCode, BoundedFormula.Realize]
  | equal _ _ =>
    rw [evalPUnit]
    simp only [encodeBoundedFormula_equal, equalCode, Nat.unpair_pair, BoundedFormula.Realize]
  | rel R _ => exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [evalPUnit]
    have hlt₁ : encodeBoundedFormula φ₁ <
        Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) :=
      lt_impCode_left _ _
    have hlt₂ : encodeBoundedFormula φ₂ <
        Nat.pair 3 (Nat.pair (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)) :=
      lt_impCode_right _ _
    have h₁ := ih₁ xs; have h₂ := ih₂ xs
    simp only [encodeBoundedFormula_imp, impCode, Nat.unpair_pair, hlt₁, hlt₂, ↓reduceDIte,
      Bool.or_eq_true, Bool.not_eq_true', BoundedFormula.realize_imp]
    cases he₁ : evalPUnit (encodeBoundedFormula φ₁) <;>
      cases he₂ : evalPUnit (encodeBoundedFormula φ₂) <;> simp_all
  | all φ ih =>
    rw [evalPUnit]
    have hlt : encodeBoundedFormula φ < Nat.pair 4 (encodeBoundedFormula φ) := lt_allCode _
    simp only [encodeBoundedFormula_all, allCode, Nat.unpair_pair, hlt, ↓reduceDIte,
      BoundedFormula.realize_all]
    exact ⟨fun h x ↦ (ih (Fin.snoc xs x)).1 h,
      fun h ↦ (ih (Fin.snoc xs PUnit.unit)).2 (h PUnit.unit)⟩

/-- The complete theory `Language.empty.completeTheory PUnit` of a one-element structure in the
empty language is decidable. -/
theorem isDecidable_completeTheory_punit :
    (@Language.completeTheory Language.empty PUnit.{1} Language.emptyStructure).IsDecidable := by
  let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  rw [(completeTheory_isDeductivelyClosed (L := Language.empty) PUnit.{1}).isDecidable_iff]
  refine (computablePred_and (computablePred_isSentenceCode Language.empty)
    (Computable.computablePred (p := fun c ↦ evalPUnit c = true)
      (computable_evalPUnit.of_eq fun _ ↦ by simp))).of_eq fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, rfl⟩, heval⟩; refine ⟨σ, Language.mem_completeTheory.2 ?_, rfl⟩
    simpa [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → PUnit.{1}) Empty.elim] using
      (evalPUnit_encodeBoundedFormula σ default).1 heval
  · rintro ⟨σ, hσ, rfl⟩; refine ⟨⟨σ, rfl⟩, (evalPUnit_encodeBoundedFormula σ default).2 ?_⟩
    rw [Language.mem_completeTheory] at hσ
    simpa [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → PUnit.{1}) Empty.elim] using hσ

private def cardGeBody (L : Language.{0, 0}) (n : ℕ) : L.BoundedFormula Empty n :=
  ((List.finRange n).flatMap fun i ↦ (List.finRange n).filterMap fun j ↦
    if i.val < j.val then some (∼((&i).bdEqual (&j))) else none).foldr (· ⊓ ·) ⊤
private def cardGeSent (L : Language.{0, 0}) (n : ℕ) : L.Sentence := (cardGeBody L n).exs
private def cardEqSent (L : Language.{0, 0}) (n : ℕ) : L.Sentence :=
  cardGeSent L n ⊓ ∼(cardGeSent L (n + 1))

private lemma realize_cardGeSent_iff {L : Language.{0, 0}} (M : Type*) [L.Structure M] (n : ℕ) :
    M ⊨ cardGeSent L n ↔ ∃ f : Fin n → M, Function.Injective f := by
  change (cardGeBody L n).exs.Realize (default : Empty → M) ↔ _
  rw [BoundedFormula.realize_exs]; refine exists_congr fun f ↦ ?_
  simp only [cardGeBody, BoundedFormula.realize_foldr_inf, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  refine ⟨fun h i j hij ↦ by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h' : f i ≠ f j := by simpa using h _ ⟨i, j, hlt, rfl⟩
        exact h' hij
      · have h' : f j ≠ f i := by simpa using h _ ⟨j, i, hgt, rfl⟩
        exact h' hij.symm,
    fun hf _ ⟨i, j, hlt, hEq⟩ ↦ hEq ▸ by
      simpa using fun heq ↦ Nat.ne_of_lt hlt (congrArg Fin.val (hf heq))⟩

private lemma realize_cardEqSent_iff {L : Language.{0, 0}} (M : Type*) [L.Structure M] (n : ℕ) :
    M ⊨ cardEqSent L n ↔ (M ⊨ cardGeSent L n) ∧ ¬ (M ⊨ cardGeSent L (n + 1)) := by
  change BoundedFormula.Realize (cardGeSent L n ⊓ ∼(cardGeSent L (n + 1))) default default ↔ _
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_not]; rfl

private lemma encodeBoundedFormula_exs {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    encodeBoundedFormula φ.exs = exCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.exs, encodeBoundedFormula_exs φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeSentence_cardGeSent (L : Language.{0, 0}) [ComputableLanguage L] (n : ℕ) :
    encodeSentence (cardGeSent L n) =
      exCode^[n] (((List.range n).flatMap fun i ↦ (List.range n).filterMap fun j ↦
        if i < j then some (negCode (equalCode (varCode (2 * i + 1)) (varCode (2 * j + 1))))
        else none).foldr andCode topCode) := by
  change encodeBoundedFormula (cardGeBody L n).exs = _; rw [encodeBoundedFormula_exs]; congr 1
  have hfold : ∀ l : List (L.BoundedFormula Empty n),
      encodeBoundedFormula (l.foldr (· ⊓ ·) ⊤) =
        (l.map encodeBoundedFormula).foldr andCode topCode := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_inf, ih]
  rw [cardGeBody, hfold]; congr 1
  have hfinRange : (List.finRange n).map Fin.val = List.range n := List.ext_getElem (by simp)
    fun _ _ _ ↦ by simp
  rw [← hfinRange, List.flatMap_map, List.map_flatMap]; congr 1; funext i
  rw [List.filterMap_map, List.map_filterMap]; congr 1; funext j
  change Option.map encodeBoundedFormula (if i.val < j.val then some _ else none) =
    if i.val < j.val then some _ else none
  split_ifs <;> rfl

private lemma primrec_encodeSentence_not_cardEqSent (L : Language.{0, 0}) [ComputableLanguage L] :
    Primrec fun n ↦ encodeSentence (∼(cardEqSent L (n + 1))) := by
  have hvar : Primrec fun i : ℕ ↦ varCode (2 * i + 1) :=
    primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  have hpair : Primrec₂ fun i j : ℕ ↦
      if i < j then some (negCode (equalCode (varCode (2 * i + 1)) (varCode (2 * j + 1))))
      else none :=
    (Primrec.ite Primrec.nat_lt (Primrec.option_some.comp (primrec_negCode.comp
      (primrec₂_equalCode.comp (hvar.comp Primrec.fst) (hvar.comp Primrec.snd))))
      (Primrec.const none)).to₂
  have hlist := Primrec.list_flatMap Primrec.list_range
    (Primrec.listFilterMap (Primrec.list_range.comp Primrec.fst)
      (hpair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hbody := Primrec.list_foldr hlist (Primrec.const topCode)
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hge : Primrec fun n : ℕ ↦ encodeSentence (cardGeSent L n) :=
    (Primrec.nat_iterate Primrec.id hbody (primrec_exCode.comp Primrec.snd).to₂).of_eq fun n ↦
      (encodeSentence_cardGeSent L n).symm
  exact (primrec_negCode.comp (primrec₂_andCode.comp (hge.comp Primrec.succ)
    (primrec_negCode.comp (hge.comp (Primrec.succ.comp Primrec.succ))))).of_eq fun _ ↦ rfl

/-- Every computable first-order language `L` admits a satisfiable undecidable theory (modeled by
the infinite nontrivial carrier `ℕ`, reducing the halting problem `ComputablePred.halting_problem`).
-/
theorem exists_isSatisfiable_isUndecidable (L : Language.{0, 0}) [ComputableLanguage L] :
    ∃ T : L.Theory, T.IsSatisfiable ∧ T.IsUndecidable := by
  let H : Set ℕ := {n : ℕ | ∃ c : Nat.Partrec.Code, Encodable.encode c = n ∧ (c.eval 0).Dom}
  let T : L.Theory := (fun n ↦ ∼(cardEqSent L (n + 1))) '' H
  refine ⟨T, ?_, fun hdec ↦ ?_⟩
  · let _ : L.Structure ℕ := Language.Inhabited.trivialStructure L
    have hM : ℕ ⊨ T := (model_iff T).2 fun _ ⟨n, _, hEq⟩ ↦ hEq ▸ by
      rw [Sentence.realize_not, realize_cardEqSent_iff]
      exact fun h ↦ h.2 ((realize_cardGeSent_iff ℕ (n + 2)).2 ⟨Fin.val, Fin.val_injective⟩)
    exact Model.isSatisfiable ℕ
  · have hred : ∀ c : Nat.Partrec.Code, (c.eval 0).Dom ↔
        T.consequenceCodes (encodeSentence (∼(cardEqSent L (Encodable.encode c + 1)))) := by
      intro c; rw [consequenceCodes_encodeSentence_iff]
      refine ⟨fun hc ↦ models_sentence_of_mem ⟨Encodable.encode c, ⟨c, rfl, hc⟩, rfl⟩,
        fun hmod ↦ Classical.byContradiction fun hc ↦ ?_⟩
      set n := Encodable.encode c
      let _ : L.Structure (Fin (n + 1)) := Language.Inhabited.trivialStructure L
      have hM : Fin (n + 1) ⊨ T := (model_iff T).2 fun _ ⟨_, ⟨c', rfl, hc'⟩, hEq⟩ ↦ hEq ▸ by
        rw [Sentence.realize_not, realize_cardEqSent_iff]; intro ⟨h1, h2⟩
        have hne : Encodable.encode c' ≠ n := fun h ↦ hc (Encodable.encode_injective h ▸ hc')
        obtain ⟨f, hf⟩ := (realize_cardGeSent_iff (Fin (n + 1)) _).1 h1
        have hle : Encodable.encode c' + 1 ≤ n + 1 := by
          simpa using Fintype.card_le_of_injective f hf
        exact h2 ((realize_cardGeSent_iff (Fin (n + 1)) _).2
          ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩)
      have hsat := hmod.realize_sentence (Fin (n + 1))
      rw [Sentence.realize_not, realize_cardEqSent_iff] at hsat
      refine hsat ⟨(realize_cardGeSent_iff (Fin (n + 1)) (n + 1)).2 ⟨id, Function.injective_id⟩,
        fun hgt ↦ ?_⟩
      obtain ⟨g, hg⟩ := (realize_cardGeSent_iff (Fin (n + 1)) (n + 2)).1 hgt
      have hcard := Fintype.card_le_of_injective g hg; simp at hcard
    exact ComputablePred.halting_problem 0
      ((computablePred_comp hdec
        ((primrec_encodeSentence_not_cardEqSent L).comp Primrec.encode).to_comp).of_eq
        fun c ↦ (hred c).symm)

end Theory

end FirstOrder.Language
