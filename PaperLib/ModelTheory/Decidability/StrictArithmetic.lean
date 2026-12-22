module

public import PaperLib.ModelTheory.Arithmetic.GodelCoding
public import PaperLib.ModelTheory.Arithmetic.PresburgerDecidability
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.LinearOrder.StrictOrder

/-!
# Strict Presburger Arithmetic and Strict Robinson Arithmetic $\mathsf{Q}_<$

Defines `FirstOrder.Language.strictPresburger` (`(0, 1, +, <)`) and
`FirstOrder.Language.strictArithmetic` (`(0, 1, +, *, <)`) over `FirstOrder.Language.strictOrder`,
proves `ComputableLanguage` instances, builds compatible structures, numeral terms, translation
into `Language.orderedPresburger`, and decidability of `Language.strictPresburger.completeTheory ℕ`,
axiomatizes `FirstOrder.StrictArithmetic.robinsonQLt` ($\mathsf{Q}_<$), proves numeral and order
laws in `robinsonQLt`, and transfers $\Delta_0$-absoluteness and $\Sigma_1$-completeness from
`Language.arithmetic`.

## Main declarations

- `FirstOrder.Language`: `strictPresburger`, `card_strictPresburger`, `strictArithmetic`,
  `card_strictArithmetic`, `instComputableLanguageStrictOrder`,
  `instComputableLanguageStrictPresburger`, `instComputableLanguageStrictArithmetic`,
  `strictArithmeticFuncEquiv`, `strictArithmeticRelEquiv`,
  `instDecidableEqSigmaStrictArithmeticFunc`, `instDecidableEqSigmaStrictArithmeticRel`,
  `instPrimcodableSigmaStrictArithmeticFunc`, `instPrimcodableSigmaStrictArithmeticRel`.
- `FirstOrder.StrictPresburger`: `numeralTerm`, `evalNumeral`, `CompatibleStrictPresburger`,
  `strictPresburgerToOrderedTerm`/`Formula`/`Sentence`,
  `realize_strictPresburgerToOrderedFormula_iff`,
  `completeTheory_strictPresburger_nat_isDecidable`.
- `FirstOrder.StrictArithmetic`: `numeralTerm`, `evalNumeral`, `CompatibleStrictArithmetic`,
  `robinsonQLt`, `Nat.models_robinsonQLt`, `not_models_robinsonQLt_nnrat`, `evalNumeral_*`,
  `provable_numeralTerm_*`, `relMap_*`, `arithToStrictTerm`, `arithToStrictBoundedFormula`,
  `realize_arithToStrict_isOrderDelta0_evalNumeral_iff`,
  `realize_arithToStrict_isOrderSigma1_evalNumeral`.

## References

* Saeed Salehi, *A Reunion of Gödel, Tarski, Carnap, and Rosser* (`A Reunion of Godel, Tarski,
  Carnap, and Rosser`)*, arXiv:2210.04502 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder

/-! ### 1. Strict Presburger and Strict Arithmetic Signatures -/

namespace Language

/-- First-order language of strict Presburger arithmetic `(0, 1, +, <)`. -/
def strictPresburger : Language.{0, 0} := Language.sum Language.presburger Language.strictOrder

theorem strictPresburger_def :
    Language.strictPresburger = Language.sum Language.presburger Language.strictOrder := rfl

instance instIsStrictOrderedStrictPresburger : Language.IsStrictOrdered Language.strictPresburger :=
  inferInstanceAs (Language.IsStrictOrdered (Language.sum Language.presburger Language.strictOrder))

/-- First-order language of strict arithmetic `(0, 1, +, *, <)`. -/
def strictArithmetic : Language.{0, 0} := Language.sum Language.semiring Language.strictOrder

theorem strictArithmetic_def :
    Language.strictArithmetic = Language.sum Language.semiring Language.strictOrder := rfl

instance instIsStrictOrderedStrictArithmetic : Language.IsStrictOrdered Language.strictArithmetic :=
  inferInstanceAs (Language.IsStrictOrdered (Language.sum Language.semiring Language.strictOrder))

/-- Equivalence enumerating `(0, 1, +, <)` in `Language.strictPresburger`. -/
def strictPresburgerSymbolsEquiv : Language.strictPresburger.Symbols ≃ Fin 4 where
  toFun
    | .inl ⟨0, .inl .zero⟩ => 0 | .inl ⟨0, .inl .one⟩ => 1 | .inl ⟨2, .inl .add⟩ => 2
    | .inl ⟨_, .inr f⟩ => Empty.elim f | .inr ⟨_, .inl r⟩ => Empty.elim r | .inr ⟨2, .inr .lt⟩ => 3
  invFun | 0 => .inl ⟨0, .inl .zero⟩ | 1 => .inl ⟨0, .inl .one⟩
         | 2 => .inl ⟨2, .inl .add⟩ | 3 => .inr ⟨2, .inr .lt⟩
  left_inv
    | .inl ⟨0, .inl .zero⟩ => rfl | .inl ⟨0, .inl .one⟩ => rfl | .inl ⟨2, .inl .add⟩ => rfl
    | .inl ⟨_, .inr f⟩ => Empty.elim f | .inr ⟨_, .inl r⟩ => Empty.elim r
    | .inr ⟨2, .inr .lt⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

instance strictPresburger.instFintypeSymbols : Fintype Language.strictPresburger.Symbols :=
  Fintype.ofEquiv (Fin 4) strictPresburgerSymbolsEquiv.symm

@[simp, grind =] theorem card_strictPresburger : Language.strictPresburger.card = 4 := by
  have h := Fintype.card_congr strictPresburgerSymbolsEquiv
  rw [Language.card, Cardinal.mk_fintype, h]; rfl

/-- Equivalence enumerating `(0, 1, +, *, <)` in `Language.strictArithmetic`. -/
def strictArithmeticSymbolsEquiv : Language.strictArithmetic.Symbols ≃ Fin 5 where
  toFun
    | .inl ⟨0, .inl .zero⟩ => 0 | .inl ⟨0, .inl .one⟩ => 1 | .inl ⟨2, .inl .add⟩ => 2
    | .inl ⟨2, .inl .mul⟩ => 3 | .inl ⟨_, .inr f⟩ => Empty.elim f
    | .inr ⟨_, .inl r⟩ => Empty.elim r | .inr ⟨2, .inr .lt⟩ => 4
  invFun | 0 => .inl ⟨0, .inl .zero⟩ | 1 => .inl ⟨0, .inl .one⟩
         | 2 => .inl ⟨2, .inl .add⟩ | 3 => .inl ⟨2, .inl .mul⟩ | 4 => .inr ⟨2, .inr .lt⟩
  left_inv
    | .inl ⟨0, .inl .zero⟩ => rfl | .inl ⟨0, .inl .one⟩ => rfl | .inl ⟨2, .inl .add⟩ => rfl
    | .inl ⟨2, .inl .mul⟩ => rfl | .inl ⟨_, .inr f⟩ => Empty.elim f
    | .inr ⟨_, .inl r⟩ => Empty.elim r | .inr ⟨2, .inr .lt⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl

instance strictArithmetic.instFintypeSymbols : Fintype Language.strictArithmetic.Symbols :=
  Fintype.ofEquiv (Fin 5) strictArithmeticSymbolsEquiv.symm

@[simp, grind =] theorem card_strictArithmetic : Language.strictArithmetic.card = 5 := by
  have h := Fintype.card_congr strictArithmeticSymbolsEquiv
  rw [Language.card, Cardinal.mk_fintype, h]; rfl

private lemma computablePred_finiteRange (F : ℕ → Type) (enc : ∀ n, F n → ℕ)
    (l : List (Σ n, F n)) (hl : ∀ n (x : F n), ⟨n, x⟩ ∈ l) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F p.1, enc p.1 x = p.2 := by
  let ps := l.map fun s ↦ (s.1, enc s.1 s.2)
  have hmem : Primrec fun p : ℕ × ℕ ↦ ps.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const ps) (Primrec.const false) (Primrec.or.comp
      ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      (l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true) ↔ p ∈ l' := fun l' p ↦ by
    induction l' with | nil => simp | cons _ _ ih => simp [ih]
  refine ((Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (ps.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff ps)).of_eq fun ⟨n, c⟩ ↦ ?_
  simp only [ps, List.mem_map, Prod.mk.injEq, Sigma.exists]
  exact ⟨fun ⟨_, x, _, h1, h2⟩ ↦ by subst h1; exact ⟨x, h2⟩, fun ⟨x, hx⟩ ↦ ⟨n, x, hl n x, rfl, hx⟩⟩

@[instance_reducible]
private def ofFiniteLists (L : Language.{0, 0})
    (ef : ∀ n, L.Functions n → ℕ) (hef : ∀ n, Function.Injective (ef n))
    (lf : List (Σ n, L.Functions n)) (hlf : ∀ n (f : L.Functions n), ⟨n, f⟩ ∈ lf)
    (er : ∀ n, L.Relations n → ℕ) (her : ∀ n, Function.Injective (er n))
    (lr : List (Σ n, L.Relations n)) (hlr : ∀ n (r : L.Relations n), ⟨n, r⟩ ∈ lr) :
    ComputableLanguage L where
  encodeFunc {n} := ef n; encodeFunc_injective {n} := hef n
  encodeRel {n} := er n; encodeRel_injective {n} := her n
  computablePred_funcRange := computablePred_finiteRange L.Functions ef lf hlf
  computablePred_relRange := computablePred_finiteRange L.Relations er lr hlr

/-- `FirstOrder.Language.strictOrder` is a computable language. -/
@[no_expose] instance instComputableLanguageStrictOrder :
    ComputableLanguage Language.strictOrder :=
  ofFiniteLists Language.strictOrder (fun _ ↦ Empty.elim) (fun _ f ↦ f.elim) [] (fun _ f ↦ f.elim)
    (fun _ r ↦ match r with | .lt => 0) (fun _ r₁ r₂ _ ↦ Subsingleton.elim r₁ r₂)
    [⟨2, .lt⟩] (fun _ r ↦ by cases r; simp)

/-- `FirstOrder.Language.strictPresburger` is a computable language. -/
instance instComputableLanguageStrictPresburger : ComputableLanguage Language.strictPresburger :=
  Language.instComputableLanguageSum Language.presburger Language.strictOrder

/-- `FirstOrder.Language.strictArithmetic` is a computable language. -/
instance instComputableLanguageStrictArithmetic : ComputableLanguage Language.strictArithmetic :=
  Language.instComputableLanguageSum Language.semiring Language.strictOrder

/-- Explicit bijection between `Σ n, Language.strictArithmetic.Functions n` and `Fin 4`. -/
def strictArithmeticFuncEquiv : (Σ n, Language.strictArithmetic.Functions n) ≃ Fin 4 where
  toFun
    | ⟨0, .inl .zero⟩ => 0 | ⟨0, .inl .one⟩ => 1
    | ⟨2, .inl .add⟩ => 2 | ⟨2, .inl .mul⟩ => 3 | ⟨_, .inr f⟩ => Empty.elim f
  invFun | 0 => ⟨0, .inl .zero⟩ | 1 => ⟨0, .inl .one⟩ | 2 => ⟨2, .inl .add⟩ | 3 => ⟨2, .inl .mul⟩
  left_inv
    | ⟨0, .inl .zero⟩ => rfl | ⟨0, .inl .one⟩ => rfl
    | ⟨2, .inl .add⟩ => rfl | ⟨2, .inl .mul⟩ => rfl | ⟨_, .inr f⟩ => Empty.elim f
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Explicit bijection between `Σ n, Language.strictArithmetic.Relations n` and `Fin 1`. -/
def strictArithmeticRelEquiv : (Σ n, Language.strictArithmetic.Relations n) ≃ Fin 1 where
  toFun | ⟨_, .inl r⟩ => Empty.elim r | ⟨2, .inr .lt⟩ => 0
  invFun | 0 => ⟨2, .inr .lt⟩
  left_inv | ⟨_, .inl r⟩ => Empty.elim r | ⟨2, .inr .lt⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl

/-- Canonical `DecidableEq` on `Σ n, Language.strictArithmetic.Functions n`. -/
instance instDecidableEqSigmaStrictArithmeticFunc :
    DecidableEq (Σ n, Language.strictArithmetic.Functions n) :=
  strictArithmeticFuncEquiv.injective.decidableEq

/-- Canonical `DecidableEq` on `Σ n, Language.strictArithmetic.Relations n`. -/
instance instDecidableEqSigmaStrictArithmeticRel :
    DecidableEq (Σ n, Language.strictArithmetic.Relations n) :=
  strictArithmeticRelEquiv.injective.decidableEq

/-- Canonical `Primcodable` on `Σ n, Language.strictArithmetic.Functions n`. -/
instance instPrimcodableSigmaStrictArithmeticFunc :
    Primcodable (Σ n, Language.strictArithmetic.Functions n) :=
  Primcodable.ofEquiv (Fin 4) strictArithmeticFuncEquiv

/-- Canonical `Primcodable` on `Σ n, Language.strictArithmetic.Relations n`. -/
instance instPrimcodableSigmaStrictArithmeticRel :
    Primcodable (Σ n, Language.strictArithmetic.Relations n) :=
  Primcodable.ofEquiv (Fin 1) strictArithmeticRelEquiv

end Language

/-! ### 2. Strict Presburger Terms, Compatibility, Numerals, and Translation -/

namespace StrictPresburger

open Language Language.Structure

/-- Nullary constant symbol `0` in `Language.strictPresburger`. -/
abbrev zeroFunc : Language.strictPresburger.Functions 0 :=
  Sum.inl (presburgerFunc.zero : Language.presburger.Functions 0)

/-- Nullary constant symbol `1` in `Language.strictPresburger`. -/
abbrev oneFunc : Language.strictPresburger.Functions 0 :=
  Sum.inl (presburgerFunc.one : Language.presburger.Functions 0)

/-- Binary addition symbol `+` in `Language.strictPresburger`. -/
abbrev addFunc : Language.strictPresburger.Functions 2 :=
  Sum.inl (presburgerFunc.add : Language.presburger.Functions 2)

section TermAlgebra
variable {α : Type*}
/-- Zero term `0` in `Language.strictPresburger.Term α`. -/
instance instZeroTerm : Zero (Language.strictPresburger.Term α) := ⟨Constants.term zeroFunc⟩

theorem zero_def : (0 : Language.strictPresburger.Term α) = Constants.term zeroFunc := rfl

/-- Unit term `1` in `Language.strictPresburger.Term α`. -/
instance instOneTerm : One (Language.strictPresburger.Term α) := ⟨Constants.term oneFunc⟩

theorem one_def : (1 : Language.strictPresburger.Term α) = Constants.term oneFunc := rfl

/-- Binary addition of terms in `Language.strictPresburger.Term α`. -/
instance instAddTerm : Add (Language.strictPresburger.Term α) := ⟨addFunc.apply₂⟩

theorem add_def (t₁ t₂ : Language.strictPresburger.Term α) : t₁ + t₂ = addFunc.apply₂ t₁ t₂ := rfl

/-- Explicit numeral term (`0 ↦ 0`, `1 ↦ 1`, `n + 2 ↦ numeralTerm (n + 1) + 1`). -/
def numeralTerm : ℕ → Language.strictPresburger.Term α
  | 0 => 0 | 1 => 1 | n + 2 => numeralTerm (n + 1) + 1

@[simp, grind =] theorem numeralTerm_zero :
    (numeralTerm 0 : Language.strictPresburger.Term α) = 0 := rfl

@[simp, grind =] theorem numeralTerm_one :
    (numeralTerm 1 : Language.strictPresburger.Term α) = 1 := rfl

@[simp, grind =] theorem numeralTerm_succ_succ (n : ℕ) :
    (numeralTerm (n + 2) : Language.strictPresburger.Term α) = numeralTerm (n + 1) + 1 := rfl
end TermAlgebra

/-- Compatibility class for `(0, 1, +, <)` structures in `Language.strictPresburger`. -/
class CompatibleStrictPresburger (M : Type*) [Zero M] [One M] [Add M] [LT M]
    extends Language.strictPresburger.Structure M where
  /-- Interpretation of `zeroFunc` agrees with `0`. -/
  funMap_zero : ∀ x, funMap (zeroFunc : Language.strictPresburger.Constants) x = 0
  /-- Interpretation of `oneFunc` agrees with `1`. -/
  funMap_one : ∀ x, funMap (oneFunc : Language.strictPresburger.Constants) x = 1
  /-- Interpretation of `addFunc` agrees with `+`. -/
  funMap_add : ∀ x, funMap addFunc x = x 0 + x 1
  /-- Interpretation of `ltSymb` agrees with `<`. -/
  relMap_lt : ∀ x : Fin 2 → M,
    RelMap (ltSymb : Language.strictPresburger.Relations 2) x ↔ x 0 < x 1
export CompatibleStrictPresburger (funMap_zero funMap_one funMap_add relMap_lt)
attribute [simp] funMap_zero funMap_one funMap_add
/-- Every `CompatibleStrictPresburger` structure is a `StrictOrderedStructure`. -/
instance instStrictOrderedStructureOfCompatible (M : Type*) [Zero M] [One M] [Add M] [LT M]
    [CompatibleStrictPresburger M] : Language.strictPresburger.StrictOrderedStructure M where
  relMap_ltSymb := CompatibleStrictPresburger.relMap_lt

/-- Canonical `CompatibleStrictPresburger` instance on any type carrying `(0, 1, +, <)`. -/
@[instance_reducible]
def compatibleStrictPresburgerOf (M : Type*) [Zero M] [One M] [Add M] [LT M] :
    CompatibleStrictPresburger M where
  funMap {n} f x := match n, f with
    | 0, .inl .zero => 0 | 0, .inl .one => 1 | 2, .inl .add => x 0 + x 1 | _, .inr g => g.elim
  RelMap {n} r x := match n, r with | _, .inl s => s.elim | 2, .inr .lt => x 0 < x 1
  funMap_zero _ := rfl; funMap_one _ := rfl; funMap_add _ := rfl; relMap_lt _ := Iff.rfl

/-- Standard `CompatibleStrictPresburger` structure on `ℕ`. -/
instance instCompatibleStrictPresburgerNat : CompatibleStrictPresburger ℕ :=
  compatibleStrictPresburgerOf ℕ

/-- Non-compatible `Language.strictPresburger.Structure` on `ℕ` swapping `0` and `1`. -/
@[instance_reducible]
def swappedNatStructure : Language.strictPresburger.Structure ℕ where
  funMap {n} f x := match n, f with
    | 0, .inl .zero => 1 | 0, .inl .one => 0 | 2, .inl .add => x 0 + x 1 | _, .inr g => g.elim
  RelMap {n} r x := match n, r with | _, .inl s => s.elim | 2, .inr .lt => x 0 < x 1

theorem not_compatibleStrictPresburger_swappedNat :
    ¬ ∃ h : CompatibleStrictPresburger ℕ, h.toStructure = swappedNatStructure := by
  rintro ⟨h, hEq⟩; have hz := h.funMap_zero default; rw [hEq] at hz; exact one_ne_zero hz

theorem exists_nontrivial_compatibleStrictPresburger_and_not :
    (∃ S : Language.strictPresburger.Structure ℕ,
      ∃ h : CompatibleStrictPresburger ℕ, h.toStructure = S) ∧
    (∃ S : Language.strictPresburger.Structure ℕ,
      ¬ ∃ h : CompatibleStrictPresburger ℕ, h.toStructure = S) :=
  ⟨⟨(compatibleStrictPresburgerOf ℕ).toStructure, compatibleStrictPresburgerOf ℕ, rfl⟩,
    ⟨swappedNatStructure, not_compatibleStrictPresburger_swappedNat⟩⟩

/-- Evaluates the closed strict-Presburger numeral `numeralTerm n` in `M`. -/
def evalNumeral (M : Type*) [Language.strictPresburger.Structure M] (n : ℕ) : M :=
  (numeralTerm n : Language.strictPresburger.Term Empty).realize Empty.elim

theorem evalNumeral_def (M : Type*) [Language.strictPresburger.Structure M] (n : ℕ) :
    evalNumeral M n =
      (numeralTerm n : Language.strictPresburger.Term Empty).realize Empty.elim := rfl

private lemma realize_zero_term {M α : Type*} [Language.strictPresburger.Structure M] (v : α → M) :
    (0 : Language.strictPresburger.Term α).realize v = funMap zeroFunc ![] := by
  rw [zero_def, Constants.term, Term.realize_func]
  exact congrArg (funMap zeroFunc) (Subsingleton.elim _ _)

private lemma realize_one_term {M α : Type*} [Language.strictPresburger.Structure M] (v : α → M) :
    (1 : Language.strictPresburger.Term α).realize v = funMap oneFunc ![] := by
  rw [one_def, Constants.term, Term.realize_func]
  exact congrArg (funMap oneFunc) (Subsingleton.elim _ _)

private lemma realize_add_term {M α : Type*} [Language.strictPresburger.Structure M]
    (t₁ t₂ : Language.strictPresburger.Term α) (v : α → M) :
    (t₁ + t₂).realize v = funMap addFunc ![t₁.realize v, t₂.realize v] := by
  rw [add_def, Functions.apply₂, Term.realize_func]
  exact congrArg (funMap addFunc) (funext fun i ↦ by fin_cases i <;> rfl)

section Realize
variable {α M : Type*}
section Ops
variable [Zero M] [One M] [Add M] [LT M] [CompatibleStrictPresburger M]
@[simp, grind =] theorem realize_zero (v : α → M) :
    Term.realize v (0 : Language.strictPresburger.Term α) = 0 := by simp [zero_def, constantMap]

@[simp, grind =] theorem realize_one (v : α → M) :
    Term.realize v (1 : Language.strictPresburger.Term α) = 1 := by simp [one_def, constantMap]

@[simp, grind =] theorem realize_add (t₁ t₂ : Language.strictPresburger.Term α) (v : α → M) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := by simp [add_def]
end Ops
@[simp, grind =] theorem realize_numeralTerm [AddMonoidWithOne M] [LT M]
    [CompatibleStrictPresburger M] (n : ℕ) (v : α → M) :
    Term.realize v (numeralTerm n : Language.strictPresburger.Term α) = (n : M) := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [numeralTerm_succ_succ, realize_add, realize_numeralTerm (n + 1), realize_one]; norm_cast

@[simp, grind =] theorem evalNumeral_eq_natCast [AddMonoidWithOne M] [LT M]
    [CompatibleStrictPresburger M] (n : ℕ) : evalNumeral M n = (n : M) := by
  rw [evalNumeral_def, realize_numeralTerm]

@[grind =] theorem evalNumeral_nat (n : ℕ) : evalNumeral ℕ n = n := by
  rw [evalNumeral_eq_natCast, Nat.cast_id]

@[simp, grind =] theorem realize_numeralTerm_eq_evalNumeral
    (M : Type*) [Language.strictPresburger.Structure M] (n : ℕ) (v : α → M) :
    (numeralTerm n : Language.strictPresburger.Term α).realize v = evalNumeral M n := by
  match n with
  | 0 => simp only [evalNumeral_def, numeralTerm_zero, realize_zero_term]
  | 1 => simp only [evalNumeral_def, numeralTerm_one, realize_one_term]
  | n + 2 => simp only [evalNumeral_def, numeralTerm_succ_succ, realize_add_term,
      realize_numeralTerm_eq_evalNumeral M (n + 1) v, realize_one_term]
end Realize

/-- Translates a `Language.strictPresburger`-term into `Language.orderedPresburger`. -/
def strictPresburgerToOrderedTerm {α : Type*} :
    Language.strictPresburger.Term α → Language.orderedPresburger.Term α
  | .var a => .var a | .func (Sum.inl presburgerFunc.zero) _ => 0
  | .func (Sum.inl presburgerFunc.one) _ => 1
  | .func (Sum.inl presburgerFunc.add) ts =>
      strictPresburgerToOrderedTerm (ts 0) + strictPresburgerToOrderedTerm (ts 1)
  | .func (Sum.inr f) _ => Empty.elim f

/-- Translates a `Language.strictPresburger` formula into `Language.orderedPresburger`. -/
def strictPresburgerToOrderedFormula {α : Type*} :
    ∀ {n : ℕ}, Language.strictPresburger.BoundedFormula α n →
      Language.orderedPresburger.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (strictPresburgerToOrderedTerm t₁).bdEqual (strictPresburgerToOrderedTerm t₂)
  | _, .rel (Sum.inl r) _ => Empty.elim r
  | _, .rel (Sum.inr StrictOrderRel.lt) ts => Term.lt (L := Language.orderedPresburger)
      (strictPresburgerToOrderedTerm (ts 0)) (strictPresburgerToOrderedTerm (ts 1))
  | _, .imp φ₁ φ₂ => (strictPresburgerToOrderedFormula φ₁).imp (strictPresburgerToOrderedFormula φ₂)
  | _, .all φ => (strictPresburgerToOrderedFormula φ).all

/-- Translates a `Language.strictPresburger`-sentence into `Language.orderedPresburger`. -/
def strictPresburgerToOrderedSentence (σ : Language.strictPresburger.Sentence) :
    Language.orderedPresburger.Sentence := strictPresburgerToOrderedFormula σ

theorem strictPresburgerToOrderedSentence_def (σ : Language.strictPresburger.Sentence) :
    strictPresburgerToOrderedSentence σ = strictPresburgerToOrderedFormula σ := rfl

theorem realize_strictPresburgerToOrderedTerm {M : Type*} [Zero M] [One M] [Add M] [LT M] [LE M]
    [CompatibleStrictPresburger M] [OrderedPresburger.CompatibleOrderedPresburger M]
    {α : Type*} (t : Language.strictPresburger.Term α) (v : α → M) :
    (strictPresburgerToOrderedTerm t).realize v = t.realize v := by
  induction t with | var _ => rfl | func f _ ih =>
    rw [Term.realize_func]; rcases f with f | f
    · cases f with
      | zero => simp [strictPresburgerToOrderedTerm]
      | one => simp [strictPresburgerToOrderedTerm]
      | add => simp [strictPresburgerToOrderedTerm, ih 0, ih 1]
    · exact Empty.elim f

theorem realize_strictPresburgerToOrderedFormula_iff {M : Type*} [Zero M] [One M] [Add M]
    [PartialOrder M] [CompatibleStrictPresburger M]
    [OrderedPresburger.CompatibleOrderedPresburger M] {α : Type*} {n : ℕ}
    (φ : Language.strictPresburger.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (strictPresburgerToOrderedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal _ _ => simp only [strictPresburgerToOrderedFormula, BoundedFormula.realize_bdEqual,
      BoundedFormula.Realize, realize_strictPresburgerToOrderedTerm]
  | rel R _ =>
    rcases R with r | r
    · exact Empty.elim r
    · cases r; simp only [strictPresburgerToOrderedFormula, Term.realize_lt, BoundedFormula.Realize,
        realize_strictPresburgerToOrderedTerm]
      change _ ↔ RelMap (ltSymb : Language.strictPresburger.Relations 2) _; rw [relMap_lt]
  | imp _ _ ih₁ ih₂ =>
    simp only [strictPresburgerToOrderedFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [strictPresburgerToOrderedFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

theorem realize_strictPresburgerToOrderedSentence_iff {M : Type*} [Zero M] [One M] [Add M]
    [PartialOrder M] [CompatibleStrictPresburger M]
    [OrderedPresburger.CompatibleOrderedPresburger M] (σ : Language.strictPresburger.Sentence) :
    (M ⊨ strictPresburgerToOrderedSentence σ) ↔ (M ⊨ σ) := by
  simpa [Sentence.Realize, Formula.Realize, strictPresburgerToOrderedSentence] using
    realize_strictPresburgerToOrderedFormula_iff (M := M) σ default default

theorem realize_strictPresburgerToOrderedSentence_nat_iff (σ : Language.strictPresburger.Sentence) :
    (ℕ ⊨ strictPresburgerToOrderedSentence σ) ↔ (ℕ ⊨ σ) :=
  realize_strictPresburgerToOrderedSentence_iff σ

private def strictToOrderedTermCode (c : ℕ) : ℕ :=
  let body := c.unpair.2
  let zC := Language.ComputableLanguage.encodeFunc (L := Language.orderedPresburger)
    OrderedPresburger.zeroFunc
  let oC := Language.ComputableLanguage.encodeFunc (L := Language.orderedPresburger)
    OrderedPresburger.oneFunc
  let aC := Language.ComputableLanguage.encodeFunc (L := Language.orderedPresburger)
    OrderedPresburger.addFunc
  let zS := Language.ComputableLanguage.encodeFunc (L := Language.strictPresburger) zeroFunc
  let oS := Language.ComputableLanguage.encodeFunc (L := Language.strictPresburger) oneFunc
  match c.unpair.1 with
  | 0 => c
  | 1 =>
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    if n = 0 then
      if f = zS then Language.funcCode 0 zC (Encodable.encode ([] : List ℕ))
      else if f = oS then Language.funcCode 0 oC (Encodable.encode ([] : List ℕ))
      else c
    else
      let u₀ := if _ : l.getD 0 0 < c then strictToOrderedTermCode (l.getD 0 0) else 0
      let u₁ := if _ : l.getD 1 0 < c then strictToOrderedTermCode (l.getD 1 0) else 0
      Language.funcCode 2 aC (Encodable.encode [u₀, u₁])
  | _ => c
termination_by c

private lemma primrec_strictToOrderedTermCode : Primrec strictToOrderedTermCode := by
  let zC := Language.ComputableLanguage.encodeFunc (L := Language.orderedPresburger)
    OrderedPresburger.zeroFunc
  let oC := Language.ComputableLanguage.encodeFunc (L := Language.orderedPresburger)
    OrderedPresburger.oneFunc
  let aC := Language.ComputableLanguage.encodeFunc (L := Language.orderedPresburger)
    OrderedPresburger.addFunc
  let zS := Language.ComputableLanguage.encodeFunc (L := Language.strictPresburger) zeroFunc
  let oS := Language.ComputableLanguage.encodeFunc (L := Language.strictPresburger) oneFunc
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hl0 := (Primrec.list_getD 0).comp hl (Primrec.const 0)
  have hl1 := (Primrec.list_getD 0).comp hl (Primrec.const 1)
  have hu0 := (Primrec.list_getD 0).comp Primrec.id hl0
  have hu1 := (Primrec.list_getD 0).comp Primrec.id hl1
  have hadd := Language.primrec_funcCode.comp ((Primrec.const (2, aC)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp hu0
      (Primrec.list_cons.comp hu1 (Primrec.const [])))))
  have hz0 := Primrec.ite (Primrec.eq.comp hf (Primrec.const zS))
    (Primrec.const (Language.funcCode 0 zC (Encodable.encode ([] : List ℕ))))
    (Primrec.ite (Primrec.eq.comp hf (Primrec.const oS))
      (Primrec.const (Language.funcCode 0 oC (Encodable.encode ([] : List ℕ)))) hlen)
  have hfunc := Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) hz0 hadd
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc hlen)
  have hget : ∀ (f : ℕ → ℕ) (c x : ℕ),
      ((List.range c).map f).getD x 0 = if x < c then f x else 0 := fun f c x ↦ by
    by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]
  exact (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ strictToOrderedTermCode c)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ by
      conv_rhs => rw [strictToOrderedTermCode]
      dsimp only [id_eq]
      simp only [List.length_map, List.length_range, Option.some.injEq]
      rcases h : c.unpair.1 with _ | _ | _
      · simp
      · simp only [↓reduceIte, hget]; split_ifs <;> rfl
      · simp).comp
    (Primrec.const PUnit.unit) Primrec.id

private lemma strictToOrderedTermCode_encodeTerm {α : Type*} [Encodable α]
    (t : Language.strictPresburger.Term α) :
    strictToOrderedTermCode (Language.encodeTerm t) =
      Language.encodeTerm (strictPresburgerToOrderedTerm t) := by
  induction t with
  | var _ =>
    rw [strictToOrderedTermCode, Language.encodeTerm_var, Language.varCode_def, Nat.unpair_pair]
    rfl
  | func f ts ih =>
    rcases f with f | e
    · cases f with
      | zero =>
        change strictToOrderedTermCode (Language.encodeTerm (Term.func zeroFunc ts)) =
          Language.encodeTerm (Constants.term OrderedPresburger.zeroFunc)
        rw [strictToOrderedTermCode, Language.encodeTerm_func, Language.funcCode_def,
          Nat.unpair_pair]
        simp [Constants.term, Language.encodeTerm_func, List.ofFn_zero]
      | one =>
        change strictToOrderedTermCode (Language.encodeTerm (Term.func oneFunc ts)) =
          Language.encodeTerm (Constants.term OrderedPresburger.oneFunc)
        have hne : Language.ComputableLanguage.encodeFunc (L := Language.strictPresburger)
            oneFunc ≠ Language.ComputableLanguage.encodeFunc (L := Language.strictPresburger)
            zeroFunc := fun h ↦ by
          have hinj := Language.ComputableLanguage.encodeFunc_injective h
          cases hinj
        rw [strictToOrderedTermCode, Language.encodeTerm_func, Language.funcCode_def,
          Nat.unpair_pair]
        simp [hne, Constants.term, Language.encodeTerm_func, List.ofFn_zero]
      | add =>
        change strictToOrderedTermCode (Language.encodeTerm (Term.func addFunc ts)) =
          Language.encodeTerm (OrderedPresburger.addFunc.apply₂
            (strictPresburgerToOrderedTerm (ts 0)) (strictPresburgerToOrderedTerm (ts 1)))
        have h₀ : Language.encodeTerm (ts 0) < Language.encodeTerm (Term.func addFunc ts) := by
          rw [Language.encodeTerm_func]
          exact Language.lt_funcCode_of_mem (List.mem_ofFn.2 ⟨0, rfl⟩)
        have h₁ : Language.encodeTerm (ts 1) < Language.encodeTerm (Term.func addFunc ts) := by
          rw [Language.encodeTerm_func]
          exact Language.lt_funcCode_of_mem (List.mem_ofFn.2 ⟨1, rfl⟩)
        rw [strictToOrderedTermCode, Language.encodeTerm_func, Language.funcCode_def,
          Nat.unpair_pair]
        dsimp only
        simp only [Language.encodeTerm_func, Language.funcCode_def, List.ofFn_succ,
          List.ofFn_zero, Fin.succ_zero_eq_one] at h₀ h₁
        simp only [Nat.unpair_pair, Denumerable.ofNat_encode, List.ofFn_succ, List.ofFn_zero,
          Fin.succ_zero_eq_one, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero,
          List.getD_cons_succ, h₀, h₁, ↓reduceDIte, ih 0, ih 1, Functions.apply₂,
          Language.encodeTerm_func]
        rfl
    · exact Empty.elim e

private def strictToOrderedFormulaCode (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => Language.equalCode (strictToOrderedTermCode body.unpair.1)
      (strictToOrderedTermCode body.unpair.2)
  | 2 =>
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    let t₀ := strictToOrderedTermCode (l.getD 0 0)
    let t₁ := strictToOrderedTermCode (l.getD 1 0)
    let leC := Language.ComputableLanguage.encodeRel (L := Language.orderedPresburger) leSymb
    Language.andCode (Language.relCode 2 leC (Encodable.encode [t₀, t₁]))
      (Language.negCode (Language.relCode 2 leC (Encodable.encode [t₁, t₀])))
  | 3 => Language.impCode
      (if _ : body.unpair.1 < c then strictToOrderedFormulaCode body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then strictToOrderedFormulaCode body.unpair.2 else 0)
  | 4 => Language.allCode (if _ : body < c then strictToOrderedFormulaCode body else 0)
  | _ => c
termination_by c

private lemma primrec_strictToOrderedFormulaCode : Primrec strictToOrderedFormulaCode := by
  let leC := Language.ComputableLanguage.encodeRel (L := Language.orderedPresburger) leSymb
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have heqBranch := Language.primrec₂_equalCode.comp
    (primrec_strictToOrderedTermCode.comp hb1) (primrec_strictToOrderedTermCode.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have ht₀ := primrec_strictToOrderedTermCode.comp ((Primrec.list_getD 0).comp hl (Primrec.const 0))
  have ht₁ := primrec_strictToOrderedTermCode.comp ((Primrec.list_getD 0).comp hl (Primrec.const 1))
  have hpairList (x y : List ℕ → ℕ) (hx : Primrec x) (hy : Primrec y) :
      Primrec fun hist : List ℕ ↦ Encodable.encode [x hist, y hist] :=
    Primrec.encode.comp (Primrec.list_cons.comp hx (Primrec.list_cons.comp hy (Primrec.const [])))
  have hrelBranch := Language.primrec₂_andCode.comp
    (Language.primrec_relCode.comp ((Primrec.const (2, leC)).pair (hpairList _ _ ht₀ ht₁)))
    (Language.primrec_negCode.comp
      (Language.primrec_relCode.comp ((Primrec.const (2, leC)).pair (hpairList _ _ ht₁ ht₀))))
  have himpBranch := Language.primrec₂_impCode.comp
    ((Primrec.list_getD 0).comp Primrec.id hb1) ((Primrec.list_getD 0).comp Primrec.id hb2)
  have hallBranch := Language.primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.id hbody)
  have hstep := Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
    heqBranch (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hrelBranch
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpBranch
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallBranch hlen))))
  have hget : ∀ (f : ℕ → ℕ) (c x : ℕ),
      ((List.range c).map f).getD x 0 = if x < c then f x else 0 := fun f c x ↦ by
    by_cases hlt : x < c <;> simp [hlt, List.getD_eq_getElem?_getD]
  exact (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ strictToOrderedFormulaCode c)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ by
      conv_rhs => rw [strictToOrderedFormulaCode]
      dsimp only [id_eq]
      simp only [List.length_map, List.length_range, Option.some.injEq]
      rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
      · simp
      · simp
      · simp [leC, List.getD_eq_getElem?_getD]
      · simp only [Nat.reduceEqDiff, ↓reduceIte, hget]; split_ifs <;> rfl
      · simp only [Nat.reduceEqDiff, ↓reduceIte, hget]; split_ifs <;> rfl
      · simp).comp
    (Primrec.const PUnit.unit) Primrec.id

private lemma strictToOrderedFormulaCode_encodeBoundedFormula {k : ℕ}
    (φ : Language.strictPresburger.BoundedFormula Empty k) :
    strictToOrderedFormulaCode (Language.encodeBoundedFormula φ) =
      Language.encodeBoundedFormula (strictPresburgerToOrderedFormula φ) := by
  induction φ with
  | falsum =>
    rw [strictToOrderedFormulaCode, Language.encodeBoundedFormula_falsum, Language.falsumCode_def,
      Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [strictToOrderedFormulaCode, Language.encodeBoundedFormula_equal, Language.equalCode_def,
      Nat.unpair_pair]
    simp [strictPresburgerToOrderedFormula, strictToOrderedTermCode_encodeTerm,
      Language.equalCode_def]
  | rel R ts =>
    rcases R with e | r
    · exact Empty.elim e
    · cases r
      let ltR : Language.strictPresburger.Relations 2 := Sum.inr StrictOrderRel.lt
      change strictToOrderedFormulaCode
          (Language.encodeBoundedFormula (BoundedFormula.rel ltR ts)) =
        Language.encodeBoundedFormula (Term.lt (L := Language.orderedPresburger)
          (strictPresburgerToOrderedTerm (ts 0)) (strictPresburgerToOrderedTerm (ts 1)))
      rw [strictToOrderedFormulaCode, Language.encodeBoundedFormula_rel, Language.relCode_def,
        Nat.unpair_pair]
      dsimp only
      simp only [Nat.unpair_pair, Denumerable.ofNat_encode, List.ofFn_succ, List.ofFn_zero,
        List.getD_cons_zero, List.getD_cons_succ, Term.lt, Term.le, Relations.boundedFormula₂,
        Relations.boundedFormula, Language.encodeBoundedFormula_inf,
        Language.encodeBoundedFormula_not, Language.encodeBoundedFormula_rel,
        strictToOrderedTermCode_encodeTerm]
      rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [strictToOrderedFormulaCode, Language.encodeBoundedFormula_imp, Language.impCode_def,
      Nat.unpair_pair]
    dsimp only; rw [Nat.unpair_pair]
    have h₁ := Language.lt_impCode_left (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    have h₂ := Language.lt_impCode_right (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    simp only [Language.impCode_def] at h₁ h₂
    simp only [h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all φ ih =>
    rw [strictToOrderedFormulaCode, Language.encodeBoundedFormula_all, Language.allCode_def,
      Nat.unpair_pair]
    dsimp only
    have hlt := Language.lt_allCode (Language.encodeBoundedFormula φ)
    simp only [Language.allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih]; rfl

/-- **Decidability of Strict Presburger Arithmetic**:
`(Language.strictPresburger.completeTheory ℕ).IsDecidable`. -/
theorem completeTheory_strictPresburger_nat_isDecidable :
    (Language.strictPresburger.completeTheory ℕ).IsDecidable := by
  refine Theory.isDecidable_of_computable_reduction strictPresburgerToOrderedSentence
    ⟨strictToOrderedFormulaCode, primrec_strictToOrderedFormulaCode.to_comp, fun σ ↦
      strictToOrderedFormulaCode_encodeBoundedFormula σ⟩ (fun σ ↦ ?_)
    OrderedPresburger.completeTheory_nat_isDecidable
  rw [← (Language.completeTheory.isComplete Language.strictPresburger ℕ).realize_sentence_iff σ ℕ,
    ← (Language.completeTheory.isComplete Language.orderedPresburger ℕ).realize_sentence_iff
      (strictPresburgerToOrderedSentence σ) ℕ,
    realize_strictPresburgerToOrderedSentence_nat_iff]

end StrictPresburger

/-! ### 3. Strict Arithmetic Terms, Compatibility, Numerals, and `robinsonQLt` -/

namespace StrictArithmetic

open Language Language.Structure BoundedFormula

/-- Nullary constant symbol `0` in `Language.strictArithmetic`. -/
abbrev zeroFunc : Language.strictArithmetic.Functions 0 :=
  Sum.inl (semiringFunc.zero : Language.semiring.Functions 0)

/-- Nullary constant symbol `1` in `Language.strictArithmetic`. -/
abbrev oneFunc : Language.strictArithmetic.Functions 0 :=
  Sum.inl (semiringFunc.one : Language.semiring.Functions 0)

/-- Binary addition symbol `+` in `Language.strictArithmetic`. -/
abbrev addFunc : Language.strictArithmetic.Functions 2 :=
  Sum.inl (semiringFunc.add : Language.semiring.Functions 2)

/-- Binary multiplication symbol `*` in `Language.strictArithmetic`. -/
abbrev mulFunc : Language.strictArithmetic.Functions 2 :=
  Sum.inl (semiringFunc.mul : Language.semiring.Functions 2)

section TermAlgebra
variable {α : Type*}
/-- Zero term `0` in `Language.strictArithmetic.Term α`. -/
instance instZeroTerm : Zero (Language.strictArithmetic.Term α) := ⟨Constants.term zeroFunc⟩

theorem zero_def : (0 : Language.strictArithmetic.Term α) = Constants.term zeroFunc := rfl

/-- Unit term `1` in `Language.strictArithmetic.Term α`. -/
instance instOneTerm : One (Language.strictArithmetic.Term α) := ⟨Constants.term oneFunc⟩

theorem one_def : (1 : Language.strictArithmetic.Term α) = Constants.term oneFunc := rfl

/-- Binary addition of terms in `Language.strictArithmetic.Term α`. -/
instance instAddTerm : Add (Language.strictArithmetic.Term α) := ⟨addFunc.apply₂⟩

theorem add_def (t₁ t₂ : Language.strictArithmetic.Term α) : t₁ + t₂ = addFunc.apply₂ t₁ t₂ := rfl

/-- Binary multiplication of terms in `Language.strictArithmetic.Term α`. -/
instance instMulTerm : Mul (Language.strictArithmetic.Term α) := ⟨mulFunc.apply₂⟩

theorem mul_def (t₁ t₂ : Language.strictArithmetic.Term α) : t₁ * t₂ = mulFunc.apply₂ t₁ t₂ := rfl

/-- Explicit numeral term (`0 ↦ 0`, `1 ↦ 1`, `n + 2 ↦ numeralTerm (n + 1) + 1`). -/
def numeralTerm : ℕ → Language.strictArithmetic.Term α
  | 0 => 0 | 1 => 1 | n + 2 => numeralTerm (n + 1) + 1

@[simp, grind =] theorem numeralTerm_zero :
    (numeralTerm 0 : Language.strictArithmetic.Term α) = 0 := rfl

@[simp, grind =] theorem numeralTerm_one :
    (numeralTerm 1 : Language.strictArithmetic.Term α) = 1 := rfl

@[simp, grind =] theorem numeralTerm_succ_succ (n : ℕ) :
    (numeralTerm (n + 2) : Language.strictArithmetic.Term α) = numeralTerm (n + 1) + 1 := rfl
end TermAlgebra

/-- Compatibility class for `(0, 1, +, *, <)` structures in `Language.strictArithmetic`. -/
class CompatibleStrictArithmetic (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LT M]
    extends Language.strictArithmetic.Structure M where
  /-- Interpretation of `zeroFunc` agrees with `0`. -/
  funMap_zero : ∀ x, funMap (zeroFunc : Language.strictArithmetic.Constants) x = 0
  /-- Interpretation of `oneFunc` agrees with `1`. -/
  funMap_one : ∀ x, funMap (oneFunc : Language.strictArithmetic.Constants) x = 1
  /-- Interpretation of `addFunc` agrees with `+`. -/
  funMap_add : ∀ x, funMap addFunc x = x 0 + x 1
  /-- Interpretation of `mulFunc` agrees with `*`. -/
  funMap_mul : ∀ x, funMap mulFunc x = x 0 * x 1
  /-- Interpretation of `ltSymb` agrees with `<`. -/
  relMap_lt : ∀ x : Fin 2 → M, RelMap (ltSymb : Language.strictArithmetic.Relations 2) x ↔ x 0 < x 1
export CompatibleStrictArithmetic (funMap_zero funMap_one funMap_add funMap_mul relMap_lt)
attribute [simp] funMap_zero funMap_one funMap_add funMap_mul
/-- Every `CompatibleStrictArithmetic` structure is a `StrictOrderedStructure`. -/
instance instStrictOrderedStructureOfCompatible (M : Type*) [Zero M] [One M] [Add M] [Mul M]
    [LT M] [CompatibleStrictArithmetic M] : Language.strictArithmetic.StrictOrderedStructure M where
  relMap_ltSymb := CompatibleStrictArithmetic.relMap_lt

/-- Canonical `CompatibleStrictArithmetic` instance on any type carrying `(0, 1, +, *, <)`. -/
@[instance_reducible]
def compatibleStrictArithmeticOf (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LT M] :
    CompatibleStrictArithmetic M where
  funMap {n} f x := match n, f with
    | 0, .inl .zero => 0 | 0, .inl .one => 1 | 2, .inl .add => x 0 + x 1
    | 2, .inl .mul => x 0 * x 1 | _, .inr g => g.elim
  RelMap {n} r x := match n, r with | _, .inl s => s.elim | 2, .inr .lt => x 0 < x 1
  funMap_zero _ := rfl; funMap_one _ := rfl; funMap_add _ := rfl; funMap_mul _ := rfl
  relMap_lt _ := Iff.rfl

/-- Standard `CompatibleStrictArithmetic` structure on `ℕ`. -/
instance instCompatibleStrictArithmeticNat : CompatibleStrictArithmetic ℕ :=
  compatibleStrictArithmeticOf ℕ

/-- Non-compatible `Language.strictArithmetic.Structure` on `ℕ` swapping `0` and `1`. -/
@[instance_reducible]
def swappedNatStructure : Language.strictArithmetic.Structure ℕ where
  funMap {n} f x := match n, f with
    | 0, .inl .zero => 1 | 0, .inl .one => 0 | 2, .inl .add => x 0 + x 1
    | 2, .inl .mul => x 0 * x 1 | _, .inr g => g.elim
  RelMap {n} r x := match n, r with | _, .inl s => s.elim | 2, .inr .lt => x 0 < x 1

theorem not_compatibleStrictArithmetic_swappedNat :
    ¬ ∃ h : CompatibleStrictArithmetic ℕ, h.toStructure = swappedNatStructure := by
  rintro ⟨h, hEq⟩; have hz := h.funMap_zero default; rw [hEq] at hz; exact one_ne_zero hz

theorem exists_nontrivial_compatibleStrictArithmetic_and_not :
    (∃ S : Language.strictArithmetic.Structure ℕ,
      ∃ h : CompatibleStrictArithmetic ℕ, h.toStructure = S) ∧
    (∃ S : Language.strictArithmetic.Structure ℕ,
      ¬ ∃ h : CompatibleStrictArithmetic ℕ, h.toStructure = S) :=
  ⟨⟨(compatibleStrictArithmeticOf ℕ).toStructure, compatibleStrictArithmeticOf ℕ, rfl⟩,
    ⟨swappedNatStructure, not_compatibleStrictArithmetic_swappedNat⟩⟩

/-- Evaluates the closed strict-arithmetic numeral `numeralTerm n` in `M`. -/
def evalNumeral (M : Type*) [Language.strictArithmetic.Structure M] (n : ℕ) : M :=
  (numeralTerm n : Language.strictArithmetic.Term Empty).realize Empty.elim

theorem evalNumeral_def (M : Type*) [Language.strictArithmetic.Structure M] (n : ℕ) :
    evalNumeral M n =
      (numeralTerm n : Language.strictArithmetic.Term Empty).realize Empty.elim := rfl

private lemma realize_zero_funMap {M α : Type*}
    [Language.strictArithmetic.Structure M] (v : α → M) :
    (0 : Language.strictArithmetic.Term α).realize v = funMap zeroFunc ![] := by
  rw [zero_def, Constants.term, Term.realize_func]
  exact congrArg (funMap zeroFunc) (Subsingleton.elim _ _)

private lemma realize_one_funMap {M α : Type*}
    [Language.strictArithmetic.Structure M] (v : α → M) :
    (1 : Language.strictArithmetic.Term α).realize v = funMap oneFunc ![] := by
  rw [one_def, Constants.term, Term.realize_func]
  exact congrArg (funMap oneFunc) (Subsingleton.elim _ _)

private lemma realize_add_funMap {M α : Type*} [Language.strictArithmetic.Structure M]
    (t₁ t₂ : Language.strictArithmetic.Term α) (v : α → M) :
    (t₁ + t₂).realize v = funMap addFunc ![t₁.realize v, t₂.realize v] := by
  rw [add_def, Functions.apply₂, Term.realize_func]
  exact congrArg (funMap addFunc) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_mul_funMap {M α : Type*} [Language.strictArithmetic.Structure M]
    (t₁ t₂ : Language.strictArithmetic.Term α) (v : α → M) :
    (t₁ * t₂).realize v = funMap mulFunc ![t₁.realize v, t₂.realize v] := by
  rw [mul_def, Functions.apply₂, Term.realize_func]
  exact congrArg (funMap mulFunc) (funext fun i ↦ by fin_cases i <;> rfl)

section Realize
variable {α M : Type*}
section Ops
variable [Zero M] [One M] [Add M] [Mul M] [LT M] [CompatibleStrictArithmetic M]
@[simp, grind =] theorem realize_zero (v : α → M) :
    Term.realize v (0 : Language.strictArithmetic.Term α) = 0 := by simp [zero_def, constantMap]

@[simp, grind =] theorem realize_one (v : α → M) :
    Term.realize v (1 : Language.strictArithmetic.Term α) = 1 := by simp [one_def, constantMap]

@[simp, grind =] theorem realize_add (t₁ t₂ : Language.strictArithmetic.Term α) (v : α → M) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := by simp [add_def]

@[simp, grind =] theorem realize_mul (t₁ t₂ : Language.strictArithmetic.Term α) (v : α → M) :
    Term.realize v (t₁ * t₂) = Term.realize v t₁ * Term.realize v t₂ := by simp [mul_def]
end Ops
@[simp, grind =] theorem realize_numeralTerm [AddMonoidWithOne M] [Mul M] [LT M]
    [CompatibleStrictArithmetic M] (n : ℕ) (v : α → M) :
    Term.realize v (numeralTerm n : Language.strictArithmetic.Term α) = (n : M) := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [numeralTerm_succ_succ, realize_add, realize_numeralTerm (n + 1), realize_one]; norm_cast

@[simp, grind =] theorem evalNumeral_eq_natCast [AddMonoidWithOne M] [Mul M] [LT M]
    [CompatibleStrictArithmetic M] (n : ℕ) : evalNumeral M n = (n : M) := by
  rw [evalNumeral_def, realize_numeralTerm]

@[grind =] theorem evalNumeral_nat (n : ℕ) : evalNumeral ℕ n = n := by
  rw [evalNumeral_eq_natCast, Nat.cast_id]

theorem evalNumeral_zero (M : Type*) [Language.strictArithmetic.Structure M] :
    evalNumeral M 0 = Structure.funMap zeroFunc ![] := realize_zero_funMap Empty.elim

theorem evalNumeral_one (M : Type*) [Language.strictArithmetic.Structure M] :
    evalNumeral M 1 = Structure.funMap oneFunc ![] := realize_one_funMap Empty.elim

@[simp, grind =] theorem realize_numeralTerm_eq_evalNumeral
    (M : Type*) [Language.strictArithmetic.Structure M] (n : ℕ) (v : α → M) :
    (numeralTerm n : Language.strictArithmetic.Term α).realize v = evalNumeral M n := by
  match n with
  | 0 => simp only [evalNumeral_def, numeralTerm_zero, realize_zero_funMap]
  | 1 => simp only [evalNumeral_def, numeralTerm_one, realize_one_funMap]
  | n + 2 => simp only [evalNumeral_def, numeralTerm_succ_succ, realize_add_funMap,
      realize_numeralTerm_eq_evalNumeral M (n + 1) v, realize_one_funMap]
end Realize

/-- Robinson's strict-order arithmetic `robinsonQLt` ($\mathsf{Q}_<$) in
`Language.strictArithmetic`, axiomatized by Q1–Q11 (`0, 1, +, *, <`). -/
def robinsonQLt : Language.strictArithmetic.Theory :=
  { ∀' ∼((&0 + 1) =' 0), ∀' ∀' (((&0 + 1) =' (&1 + 1)) ⟹ (&0 =' &1)),
    ∀' (∼(&0 =' 0) ⟹ ∃' (&0 =' (&1 + 1))), ∀' ((&0 + 0) =' &0),
    ∀' ∀' ((&0 + (&1 + 1)) =' ((&0 + &1) + 1)), ∀' ((&0 * 0) =' 0),
    ∀' ∀' ((&0 * (&1 + 1)) =' ((&0 * &1) + &0)), ∀' ∼((&0).bdLt 0),
    ∀' ∀' ((&0).bdLt (&1 + 1) ⇔ ((&0).bdLt &1 ⊔ (&0 =' &1))),
    ∀' ∀' (((&0).bdLt &1 ⊔ (&0 =' &1)) ⊔ (&1).bdLt &0),
    (((0 : Language.strictArithmetic.Term (Empty ⊕ Fin 0)) + 1) =' 1) }

theorem robinsonQLt_def : robinsonQLt =
    { ∀' ∼((&0 + 1) =' 0), ∀' ∀' (((&0 + 1) =' (&1 + 1)) ⟹ (&0 =' &1)),
      ∀' (∼(&0 =' 0) ⟹ ∃' (&0 =' (&1 + 1))), ∀' ((&0 + 0) =' &0),
      ∀' ∀' ((&0 + (&1 + 1)) =' ((&0 + &1) + 1)), ∀' ((&0 * 0) =' 0),
      ∀' ∀' ((&0 * (&1 + 1)) =' ((&0 * &1) + &0)), ∀' ∼((&0).bdLt 0),
      ∀' ∀' ((&0).bdLt (&1 + 1) ⇔ ((&0).bdLt &1 ⊔ (&0 =' &1))),
      ∀' ∀' (((&0).bdLt &1 ⊔ (&0 =' &1)) ⊔ (&1).bdLt &0),
      (((0 : Language.strictArithmetic.Term (Empty ⊕ Fin 0)) + 1) =' 1) } := rfl

theorem robinsonQLt_finite : robinsonQLt.Finite := by
  rw [robinsonQLt_def]; simp only [Set.finite_insert, Set.finite_singleton]

private lemma fin_snoc_default1 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

end FirstOrder.StrictArithmetic

namespace Nat

instance models_robinsonQLt : ℕ ⊨ FirstOrder.StrictArithmetic.robinsonQLt := by
  rw [FirstOrder.StrictArithmetic.robinsonQLt_def, FirstOrder.Language.Theory.model_iff]
  intro σ hσ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, Fin.snoc, Nat.add_assoc]; done)
  · simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_not, FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, FirstOrder.StrictArithmetic.realize_add,
      FirstOrder.StrictArithmetic.realize_zero, FirstOrder.StrictArithmetic.realize_one]
    intro x hx; cases x with | zero => exact absurd rfl hx | succ y => exact ⟨y, rfl⟩
  · simpa [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, Fin.snoc]
      using Nat.mul_succ
  · simpa [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, Fin.snoc]
      using fun _ _ : ℕ ↦ Nat.le_iff_lt_or_eq
  · simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_sup,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, FirstOrder.Language.Term.realize_bdLt]
    intro x y; rcases lt_trichotomy x y with h | h | h <;> tauto

end Nat

namespace FirstOrder.StrictArithmetic

open Language Language.Structure BoundedFormula

theorem robinsonQLt_isSatisfiable : robinsonQLt.IsSatisfiable := ⟨Theory.ModelType.of robinsonQLt ℕ⟩

theorem not_models_robinsonQLt_nnrat :
    let _ : CompatibleStrictArithmetic ℚ≥0 := compatibleStrictArithmeticOf ℚ≥0
    ¬ (ℚ≥0 ⊨ robinsonQLt) := by
  dsimp only; let _ : CompatibleStrictArithmetic ℚ≥0 := compatibleStrictArithmeticOf ℚ≥0
  intro hmod
  have hQ9 : ℚ≥0 ⊨ (∀' ∀' ((&0).bdLt (&1 + 1) ⇔ ((&0).bdLt &1 ⊔ (&0 =' &1))) :
      Language.strictArithmetic.Sentence) :=
    Theory.realize_sentence_of_mem robinsonQLt (by rw [robinsonQLt_def]; simp)
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, Term.realize_bdLt, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_add, realize_one, fin_snoc_default1,
    fin_snoc_single] at hQ9
  rcases (hQ9 (1 / 2) 0).mp (by norm_num) with hlt | heq
  · norm_num at hlt
  · norm_num at heq

/-! ### 4. Numeral Arithmetic and Order Laws in `robinsonQLt` -/

section RobinsonQLtLaws
private lemma realize_bdLt_strict {M : Type*} [Language.strictArithmetic.Structure M]
    {k : ℕ} (t₁ t₂ : Language.strictArithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (t₁.bdLt t₂).Realize Empty.elim xs ↔
      RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  let _ : LT M := Language.ltOfStructure Language.strictArithmetic M
  have hord : Language.strictArithmetic.StrictOrderedStructure M :=
    Language.strictOrderedStructure_ltOfStructure Language.strictArithmetic M
  rw [Term.realize_bdLt]; rfl

private lemma realize_bdLe_strict {M : Type*} [Language.strictArithmetic.Structure M]
    {k : ℕ} (t₁ t₂ : Language.strictArithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (t₁.bdLe t₂).Realize Empty.elim xs ↔
      RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] ∨
      t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) := by
  rw [Term.bdLe_def, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_bdLt_strict]

private lemma q_axioms_ops (M : Type*) [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] :
    let z : M := funMap zeroFunc ![]; let o : M := funMap oneFunc ![]
    (∀ x : M, funMap addFunc ![x, o] ≠ z) ∧
    (∀ x y : M, funMap addFunc ![x, o] = funMap addFunc ![y, o] → x = y) ∧
    (∀ x : M, funMap addFunc ![x, z] = x) ∧
    (∀ x y : M, funMap addFunc ![x, funMap addFunc ![y, o] ] =
      funMap addFunc ![funMap addFunc ![x, y], o]) ∧
    (∀ x : M, funMap mulFunc ![x, z] = z) ∧
    (∀ x y : M, funMap mulFunc ![x, funMap addFunc ![y, o] ] =
      funMap addFunc ![funMap mulFunc ![x, y], x]) ∧
    (∀ x : M, ¬ RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, z]) ∧
    (∀ x y : M, RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![x, funMap addFunc ![y, o] ] ↔
      RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, y] ∨ x = y) ∧
    (∀ x y : M, RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, y] ∨ x = y ∨
      RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![y, x]) ∧
    funMap addFunc ![z, o] = o := by
  have hm : M ⊨ robinsonQLt := inferInstance
  simp only [robinsonQLt_def, Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] at hm
  rcases hm with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
  simp only [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_bdLt_strict, realize_zero_funMap, realize_one_funMap, realize_add_funMap,
    realize_mul_funMap, fin_snoc_default1, fin_snoc_single, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h1 h2 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨h1, h2, h4, h5, h6, h7, h8, h9, fun x y ↦ ?_, h11⟩
  rcases h10 x y with (h | h) | h <;> tauto
variable {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt]
theorem evalNumeral_succ (n : ℕ) :
    evalNumeral M (n + 1) = funMap addFunc ![evalNumeral M n, funMap oneFunc ![] ] := by
  cases n with
  | zero => rw [evalNumeral_one, evalNumeral_zero]; exact (q_axioms_ops M).2.2.2.2.2.2.2.2.2.symm
  | succ n => rw [evalNumeral_def, numeralTerm_succ_succ, realize_add_funMap,
      realize_numeralTerm_eq_evalNumeral, realize_one_funMap]

theorem evalNumeral_add (m n : ℕ) :
    funMap addFunc ![evalNumeral M m, evalNumeral M n] = evalNumeral M (m + n) := by
  induction n with
  | zero => rw [evalNumeral_zero, Nat.add_zero]; exact (q_axioms_ops M).2.2.1 _
  | succ n ih =>
    rw [evalNumeral_succ, (q_axioms_ops M).2.2.2.1, ih, ← Nat.add_assoc, evalNumeral_succ]

theorem evalNumeral_mul (m n : ℕ) :
    funMap mulFunc ![evalNumeral M m, evalNumeral M n] = evalNumeral M (m * n) := by
  induction n with
  | zero =>
    rw [evalNumeral_zero, Nat.mul_zero, evalNumeral_zero]; exact (q_axioms_ops M).2.2.2.2.1 _
  | succ n ih =>
    rw [evalNumeral_succ, (q_axioms_ops M).2.2.2.2.2.1, ih, Nat.mul_succ]
    exact evalNumeral_add (m * n) m

theorem evalNumeral_injective : Function.Injective (evalNumeral M) := by
  intro m n hmn; induction m generalizing n with
  | zero => cases n with | zero => rfl | succ n =>
    rw [evalNumeral_zero, evalNumeral_succ] at hmn; exact False.elim ((q_axioms_ops M).1 _ hmn.symm)
  | succ m ih => cases n with
    | zero =>
      rw [evalNumeral_zero, evalNumeral_succ] at hmn; exact False.elim ((q_axioms_ops M).1 _ hmn)
    | succ n =>
      rw [evalNumeral_succ, evalNumeral_succ] at hmn
      exact congrArg Nat.succ (ih ((q_axioms_ops M).2.1 _ _ hmn))

@[simp, grind =] theorem evalNumeral_eq_iff (m n : ℕ) :
    evalNumeral M m = evalNumeral M n ↔ m = n := evalNumeral_injective.eq_iff

theorem relMap_lt_evalNumeral_iff (x : M) (n : ℕ) :
    RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, evalNumeral M n] ↔
      ∃ k < n, x = evalNumeral M k := by
  induction n with
  | zero => rw [evalNumeral_zero]; exact ⟨fun h ↦ False.elim ((q_axioms_ops M).2.2.2.2.2.2.1 x h),
      fun ⟨k, hk, _⟩ ↦ False.elim (Nat.not_lt_zero k hk)⟩
  | succ n ih =>
    rw [evalNumeral_succ, (q_axioms_ops M).2.2.2.2.2.2.2.1, ih]; refine ⟨?_, ?_⟩
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨k, hk, h⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, h⟩
      · exact Or.inr h

theorem relMap_lt_evalNumeral_iff_fin (x : M) (n : ℕ) :
    RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, evalNumeral M n] ↔
      ∃ i : Fin n, x = evalNumeral M i.val := by
  rw [relMap_lt_evalNumeral_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.val, i.isLt, h⟩⟩

theorem relMap_le_evalNumeral_iff (x : M) (n : ℕ) :
    (RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, evalNumeral M n] ∨
      x = evalNumeral M n) ↔ ∃ k ≤ n, x = evalNumeral M k := by
  rw [relMap_lt_evalNumeral_iff]; refine ⟨?_, ?_⟩
  · rintro (⟨k, hk, h⟩ | h)
    · exact ⟨k, hk.le, h⟩
    · exact ⟨n, le_rfl, h⟩
  · rintro ⟨k, hk, h⟩; rcases lt_or_eq_of_le hk with hlt | rfl
    · exact Or.inl ⟨k, hlt, h⟩
    · exact Or.inr h

theorem relMap_lt_trichotomy (x y : M) :
    RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, y] ∨ x = y ∨
      RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![y, x] :=
  (q_axioms_ops M).2.2.2.2.2.2.2.2.1 x y

theorem relMap_lt_evalNumeral_trichotomy (x : M) (n : ℕ) :
    RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![x, evalNumeral M n] ∨
      x = evalNumeral M n ∨
      RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![evalNumeral M n, x] :=
  relMap_lt_trichotomy x (evalNumeral M n)

@[simp, grind =] theorem evalNumeral_lt_evalNumeral_iff (m n : ℕ) :
    RelMap (ltSymb : Language.strictArithmetic.Relations 2)
      ![evalNumeral M m, evalNumeral M n] ↔ m < n := by
  rw [relMap_lt_evalNumeral_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ (evalNumeral_injective h) ▸ hk, fun hmn ↦ ⟨m, hmn, rfl⟩⟩

@[grind =] theorem evalNumeral_le_evalNumeral_iff (m n : ℕ) :
    (RelMap (ltSymb : Language.strictArithmetic.Relations 2)
        ![evalNumeral M m, evalNumeral M n] ∨
      evalNumeral M m = evalNumeral M n) ↔ m ≤ n := by
  rw [relMap_le_evalNumeral_iff]
  exact ⟨fun ⟨k, hk, h⟩ ↦ (evalNumeral_injective h) ▸ hk, fun hmn ↦ ⟨m, hmn, rfl⟩⟩

theorem lt_of_le_of_evalNumeral_lt {w : M} {d w₀ : ℕ} (hd : d ≤ w₀)
    (hw : RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![evalNumeral M w₀, w]) :
    RelMap (ltSymb : Language.strictArithmetic.Relations 2) ![evalNumeral M d, w] := by
  rcases relMap_lt_trichotomy (evalNumeral M d) w with hlt | rfl | hgt
  · exact hlt
  · rw [evalNumeral_lt_evalNumeral_iff] at hw; omega
  · obtain ⟨k, hk, rfl⟩ := (relMap_lt_evalNumeral_iff w d).mp hgt
    rw [evalNumeral_lt_evalNumeral_iff] at hw; omega
end RobinsonQLtLaws

section SyntacticNumeralLaws
theorem provable_numeralTerm_add (m n : ℕ) :
    robinsonQLt.Provable
      (((numeralTerm m + numeralTerm n : Language.strictArithmetic.Term (Empty ⊕ Fin 0)) ='
        numeralTerm (m + n)) : Language.strictArithmetic.Sentence) := by
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    realize_add_funMap, realize_numeralTerm_eq_evalNumeral, evalNumeral_add]

theorem provable_numeralTerm_mul (m n : ℕ) :
    robinsonQLt.Provable
      (((numeralTerm m * numeralTerm n : Language.strictArithmetic.Term (Empty ⊕ Fin 0)) ='
        numeralTerm (m * n)) : Language.strictArithmetic.Sentence) := by
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    realize_mul_funMap, realize_numeralTerm_eq_evalNumeral, evalNumeral_mul]

theorem provable_numeralTerm_ne {m n : ℕ} (hmn : m ≠ n) :
    robinsonQLt.Provable
      (∼((numeralTerm m : Language.strictArithmetic.Term (Empty ⊕ Fin 0)) =' numeralTerm n) :
        Language.strictArithmetic.Sentence) := by
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_numeralTerm_eq_evalNumeral]
  exact fun heq ↦ hmn (evalNumeral_injective heq)
end SyntacticNumeralLaws

/-! ### 5. Bridge from `Language.arithmetic`, $\Delta_0$-Absoluteness, $\Sigma_1$-Completeness -/

/-- Translates a `Language.arithmetic`-term into `Language.strictArithmetic`. -/
def arithToStrictTerm {α : Type*} : Language.arithmetic.Term α → Language.strictArithmetic.Term α
  | .var a => .var a
  | .func (.inl .zero) _ => 0 | .func (.inl .one) _ => 1
  | .func (.inl .add) ts => arithToStrictTerm (ts 0) + arithToStrictTerm (ts 1)
  | .func (.inl .mul) ts => arithToStrictTerm (ts 0) * arithToStrictTerm (ts 1)
  | .func (.inr f) _ => Empty.elim f

@[simp, grind =] theorem arithToStrictTerm_var {α : Type*} (a : α) :
    arithToStrictTerm (.var a : Language.arithmetic.Term α) = .var a := rfl

@[simp, grind =] theorem arithToStrictTerm_zero {α : Type*} :
    arithToStrictTerm (0 : Language.arithmetic.Term α) = 0 := rfl

@[simp, grind =] theorem arithToStrictTerm_one {α : Type*} :
    arithToStrictTerm (1 : Language.arithmetic.Term α) = 1 := rfl

@[simp, grind =] theorem arithToStrictTerm_add {α : Type*} (t₁ t₂ : Language.arithmetic.Term α) :
    arithToStrictTerm (t₁ + t₂) = arithToStrictTerm t₁ + arithToStrictTerm t₂ := rfl

@[simp, grind =] theorem arithToStrictTerm_mul {α : Type*} (t₁ t₂ : Language.arithmetic.Term α) :
    arithToStrictTerm (t₁ * t₂) = arithToStrictTerm t₁ * arithToStrictTerm t₂ := rfl

private lemma arithToStrictTerm_relabel {α β : Type*} (g : α → β) (t : Language.arithmetic.Term α) :
    arithToStrictTerm (t.relabel g) = (arithToStrictTerm t).relabel g := by
  induction t with | var _ => rfl | func f _ ih =>
    rcases f with f | f
    · cases f with
      | zero => simp only [Term.relabel, arithToStrictTerm, zero_def, Constants.term]
                exact congrArg (Term.func zeroFunc) (Subsingleton.elim _ _)
      | one => simp only [Term.relabel, arithToStrictTerm, one_def, Constants.term]
               exact congrArg (Term.func oneFunc) (Subsingleton.elim _ _)
      | add => simp only [Term.relabel, arithToStrictTerm, add_def, Functions.apply₂]
               exact congrArg (Term.func addFunc)
                 (funext fun i ↦ by fin_cases i <;> [exact ih 0; exact ih 1])
      | mul => simp only [Term.relabel, arithToStrictTerm, mul_def, Functions.apply₂]
               exact congrArg (Term.func mulFunc)
                 (funext fun i ↦ by fin_cases i <;> [exact ih 0; exact ih 1])
    · exact Empty.elim f

/-- Translates a `Language.arithmetic` bounded formula into `Language.strictArithmetic`. -/
def arithToStrictBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, Language.arithmetic.BoundedFormula α n →
      Language.strictArithmetic.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (arithToStrictTerm t₁).bdEqual (arithToStrictTerm t₂)
  | _, .rel (.inl r) _ => Empty.elim r
  | _, .rel (.inr .le) ts => (arithToStrictTerm (ts 0)).bdLe (arithToStrictTerm (ts 1))
  | _, .imp φ₁ φ₂ => (arithToStrictBoundedFormula φ₁).imp (arithToStrictBoundedFormula φ₂)
  | _, .all φ => (arithToStrictBoundedFormula φ).all

@[simp, grind =] theorem arithToStrictBoundedFormula_falsum {α : Type*} {n : ℕ} :
    arithToStrictBoundedFormula (⊥ : Language.arithmetic.BoundedFormula α n) = ⊥ := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_equal {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin n)) :
    arithToStrictBoundedFormula (t₁.bdEqual t₂) =
      (arithToStrictTerm t₁).bdEqual (arithToStrictTerm t₂) := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_le {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin n)) :
    arithToStrictBoundedFormula (t₁.le t₂) =
      (arithToStrictTerm t₁).bdLe (arithToStrictTerm t₂) := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_imp {α : Type*} {n : ℕ}
    (φ₁ φ₂ : Language.arithmetic.BoundedFormula α n) :
    arithToStrictBoundedFormula (φ₁.imp φ₂) =
      (arithToStrictBoundedFormula φ₁).imp (arithToStrictBoundedFormula φ₂) := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_all {α : Type*} {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula α (n + 1)) :
    arithToStrictBoundedFormula φ.all = (arithToStrictBoundedFormula φ).all := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_not {α : Type*} {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula α n) :
    arithToStrictBoundedFormula (∼φ) = ∼(arithToStrictBoundedFormula φ) := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_inf {α : Type*} {n : ℕ}
    (φ₁ φ₂ : Language.arithmetic.BoundedFormula α n) :
    arithToStrictBoundedFormula (φ₁ ⊓ φ₂) =
      arithToStrictBoundedFormula φ₁ ⊓ arithToStrictBoundedFormula φ₂ := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_sup {α : Type*} {n : ℕ}
    (φ₁ φ₂ : Language.arithmetic.BoundedFormula α n) :
    arithToStrictBoundedFormula (φ₁ ⊔ φ₂) =
      arithToStrictBoundedFormula φ₁ ⊔ arithToStrictBoundedFormula φ₂ := rfl

@[simp, grind =] theorem arithToStrictBoundedFormula_ex {α : Type*} {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula α (n + 1)) :
    arithToStrictBoundedFormula φ.ex = (arithToStrictBoundedFormula φ).ex := rfl

theorem realize_arithToStrictTerm {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M] [LT M]
    [Arithmetic.CompatibleArithmetic M] [CompatibleStrictArithmetic M] {α : Type*}
    (t : Language.arithmetic.Term α) (v : α → M) :
    (arithToStrictTerm t).realize v = t.realize v := by
  induction t with | var _ => rfl | func f _ ih =>
    rw [Term.realize_func]; rcases f with f | f
    · cases f with
      | zero => simp [arithToStrictTerm, realize_zero]
      | one => simp [arithToStrictTerm, realize_one]
      | add => simp [arithToStrictTerm, realize_add, ih 0, ih 1]
      | mul => simp [arithToStrictTerm, realize_mul, ih 0, ih 1]
    · exact Empty.elim f

theorem realize_arithToStrictBoundedFormula_iff {M : Type*} [Zero M] [One M] [Add M] [Mul M]
    [PartialOrder M] [Arithmetic.CompatibleArithmetic M] [CompatibleStrictArithmetic M]
    {α : Type*} {n : ℕ} (φ : Language.arithmetic.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (arithToStrictBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal _ _ => simp only [arithToStrictBoundedFormula, BoundedFormula.realize_bdEqual,
      BoundedFormula.Realize, realize_arithToStrictTerm]
  | rel R _ =>
    rcases R with r | r
    · exact Empty.elim r
    · cases r; simp only [arithToStrictBoundedFormula, Term.realize_bdLe, BoundedFormula.Realize,
        realize_arithToStrictTerm]
      change _ ↔ RelMap (leSymb : Language.arithmetic.Relations 2) _; rw [Arithmetic.relMap_le]
  | imp _ _ ih₁ ih₂ =>
    simp only [arithToStrictBoundedFormula_imp, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [arithToStrictBoundedFormula_all, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

@[simp, grind =] theorem realize_arithToStrictBoundedFormula_nat {α : Type*} {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ) :
    (arithToStrictBoundedFormula φ).Realize v xs ↔ φ.Realize v xs :=
  realize_arithToStrictBoundedFormula_iff φ v xs

private lemma realize_arithToStrictTerm_evalNumeral {M : Type*}
    [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] {k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → ℕ) :
    (arithToStrictTerm t).realize (Sum.elim Empty.elim (fun i ↦ evalNumeral M (xs i))) =
      evalNumeral M (t.realize (Sum.elim Empty.elim xs)) := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr _ => rfl
  | func f ts ih =>
    rw [Term.realize_func (f := f) (ts := ts)]; rcases f with f | f
    · cases f with
      | zero =>
        simp only [arithToStrictTerm, realize_zero_funMap, ← evalNumeral_zero M]
        exact congrArg (evalNumeral M) (by simp)
      | one =>
        simp only [arithToStrictTerm, realize_one_funMap, ← evalNumeral_one M]
        exact congrArg (evalNumeral M) (by simp)
      | add =>
        simp only [arithToStrictTerm, realize_add_funMap, ih 0, ih 1, evalNumeral_add]
        exact congrArg (evalNumeral M) (by simp)
      | mul =>
        simp only [arithToStrictTerm, realize_mul_funMap, ih 0, ih 1, evalNumeral_mul]
        exact congrArg (evalNumeral M) (by simp)
    · exact Empty.elim f

private lemma fin_snoc_evalNumeral {M : Type*} [Language.strictArithmetic.Structure M] {k : ℕ}
    (xs : Fin k → ℕ) (a : ℕ) :
    Fin.snoc (fun i ↦ evalNumeral M (xs i)) (evalNumeral M a) =
      fun i ↦ evalNumeral M ((Fin.snoc xs a : Fin (k + 1) → ℕ) i) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma realize_arithToStrict_bdRelabel {M : Type*} [Language.strictArithmetic.Structure M]
    {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) (x : M) :
    (arithToStrictTerm (t.relabel (Sum.map id Fin.castSucc))).realize
        (Sum.elim Empty.elim (Fin.snoc xs x)) =
      (arithToStrictTerm t).realize (Sum.elim Empty.elim xs) := by
  rw [arithToStrictTerm_relabel, Term.realize_relabel,
    show (Sum.elim Empty.elim (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc) =
      Sum.elim Empty.elim xs by ext (_ | _) <;> simp]

private lemma realize_arithToStrict_bdAllLe {M : Type*} [Language.strictArithmetic.Structure M]
    {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (arithToStrictBoundedFormula (BoundedFormula.bdAllLe t φ)).Realize Empty.elim xs ↔
      ∀ x : M, (RelMap (ltSymb : Language.strictArithmetic.Relations 2)
          ![x, (arithToStrictTerm t).realize (Sum.elim Empty.elim xs)] ∨
        x = (arithToStrictTerm t).realize (Sum.elim Empty.elim xs)) →
        (arithToStrictBoundedFormula φ).Realize Empty.elim (Fin.snoc xs x) := by
  rw [BoundedFormula.bdAllLe_def, arithToStrictBoundedFormula_all, arithToStrictBoundedFormula_imp,
    arithToStrictBoundedFormula_le, BoundedFormula.realize_all]
  refine forall_congr' fun x ↦ ?_
  rw [BoundedFormula.realize_imp, realize_bdLe_strict, realize_arithToStrict_bdRelabel,
    arithToStrictTerm_var, Term.realize_var, Sum.elim_inr, Fin.snoc_last]

private lemma realize_arithToStrict_bdExLe {M : Type*} [Language.strictArithmetic.Structure M]
    {k : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin k))
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (arithToStrictBoundedFormula (BoundedFormula.bdExLe t φ)).Realize Empty.elim xs ↔
      ∃ x : M, (RelMap (ltSymb : Language.strictArithmetic.Relations 2)
          ![x, (arithToStrictTerm t).realize (Sum.elim Empty.elim xs)] ∨
        x = (arithToStrictTerm t).realize (Sum.elim Empty.elim xs)) ∧
        (arithToStrictBoundedFormula φ).Realize Empty.elim (Fin.snoc xs x) := by
  rw [BoundedFormula.bdExLe_def, arithToStrictBoundedFormula_ex, arithToStrictBoundedFormula_inf,
    arithToStrictBoundedFormula_le, BoundedFormula.realize_ex]
  refine exists_congr fun x ↦ ?_
  rw [BoundedFormula.realize_inf, realize_bdLe_strict, realize_arithToStrict_bdRelabel,
    arithToStrictTerm_var, Term.realize_var, Sum.elim_inr, Fin.snoc_last]

/-- **$\Delta_0$-Absoluteness in `robinsonQLt`**: every `IsOrderDelta0` formula translated via
`arithToStrictBoundedFormula` is absolute at standard numerals in every `M ⊨ robinsonQLt`. -/
theorem realize_arithToStrict_isOrderDelta0_evalNumeral_iff {M : Type*}
    [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] {k : ℕ}
    {δ : Language.arithmetic.BoundedFormula Empty k} (hδ : δ.IsOrderDelta0) (xs : Fin k → ℕ) :
    (arithToStrictBoundedFormula δ).Realize Empty.elim (fun i ↦ evalNumeral M (xs i)) ↔
      δ.Realize Empty.elim xs := by
  induction hδ with
  | falsum => rfl
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => simp only [arithToStrictBoundedFormula_equal, BoundedFormula.realize_bdEqual,
        realize_arithToStrictTerm_evalNumeral]; exact evalNumeral_injective.eq_iff
    | rel R ts =>
      rcases R with r | r
      · exact r.elim
      · cases r; change (arithToStrictBoundedFormula ((ts 0).le (ts 1))).Realize _ _ ↔
          ((ts 0).le (ts 1)).Realize Empty.elim xs
        rw [arithToStrictBoundedFormula_le, realize_bdLe_strict,
          realize_arithToStrictTerm_evalNumeral, realize_arithToStrictTerm_evalNumeral,
          evalNumeral_le_evalNumeral_iff]; simp only [Term.realize_le]
  | imp _ _ ih₁ ih₂ =>
    simp only [arithToStrictBoundedFormula_imp, BoundedFormula.realize_imp, ih₁, ih₂]
  | bdAllLe _ _ ih =>
    rw [realize_arithToStrict_bdAllLe, realize_arithToStrictTerm_evalNumeral,
      BoundedFormula.realize_bdAllLe]
    refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ ?_⟩
    · have hM := h (evalNumeral M a) ((evalNumeral_le_evalNumeral_iff _ _).mpr ha)
      rw [fin_snoc_evalNumeral] at hM; exact (ih _).mp hM
    · obtain ⟨a, ha, rfl⟩ := (relMap_le_evalNumeral_iff x _).mp hx
      rw [fin_snoc_evalNumeral]; exact (ih _).mpr (h a ha)
  | bdExLe _ _ ih =>
    rw [realize_arithToStrict_bdExLe, realize_arithToStrictTerm_evalNumeral,
      BoundedFormula.realize_bdExLe]
    refine ⟨fun ⟨x, hx, hφx⟩ ↦ ?_, fun ⟨a, ha, hφa⟩ ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (relMap_le_evalNumeral_iff x _).mp hx
      rw [fin_snoc_evalNumeral] at hφx; exact ⟨a, ha, (ih _).mp hφx⟩
    · exact ⟨evalNumeral M a, (evalNumeral_le_evalNumeral_iff _ _).mpr ha,
        by rw [fin_snoc_evalNumeral]; exact (ih _).mpr hφa⟩

/-- **$\Sigma_1$-Completeness in `robinsonQLt`**: every `IsOrderSigma1` formula true in `ℕ` holds
at standard numerals in every `M ⊨ robinsonQLt` after translation. -/
theorem realize_arithToStrict_isOrderSigma1_evalNumeral {M : Type*}
    [Language.strictArithmetic.Structure M] [M ⊨ robinsonQLt] {k : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty k} (hφ : φ.IsOrderSigma1) {xs : Fin k → ℕ}
    (h : φ.Realize Empty.elim xs) :
    (arithToStrictBoundedFormula φ).Realize Empty.elim (fun i ↦ evalNumeral M (xs i)) := by
  induction hφ with
  | of_isOrderDelta0 h0 => exact (realize_arithToStrict_isOrderDelta0_evalNumeral_iff h0 xs).mpr h
  | inf _ _ ih₁ ih₂ =>
    rw [arithToStrictBoundedFormula_inf, BoundedFormula.realize_inf]
    rw [BoundedFormula.realize_inf] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [arithToStrictBoundedFormula_sup, BoundedFormula.realize_sup]
    rw [BoundedFormula.realize_sup] at h; exact h.elim (Or.inl ∘ ih₁) (Or.inr ∘ ih₂)
  | bdAllLe _ _ ih =>
    rw [realize_arithToStrict_bdAllLe, realize_arithToStrictTerm_evalNumeral]
    rw [BoundedFormula.realize_bdAllLe] at h; intro x hx
    obtain ⟨a, ha, rfl⟩ := (relMap_le_evalNumeral_iff x _).mp hx
    rw [fin_snoc_evalNumeral]; exact ih (h a ha)
  | bdExLe _ _ ih =>
    rw [realize_arithToStrict_bdExLe, realize_arithToStrictTerm_evalNumeral]
    rw [BoundedFormula.realize_bdExLe] at h; obtain ⟨a, ha, hφa⟩ := h
    exact ⟨evalNumeral M a, (evalNumeral_le_evalNumeral_iff _ _).mpr ha,
      by rw [fin_snoc_evalNumeral]; exact ih hφa⟩
  | ex _ ih =>
    rw [arithToStrictBoundedFormula_ex, BoundedFormula.realize_ex]
    rw [BoundedFormula.realize_ex] at h; obtain ⟨a, ha⟩ := h
    exact ⟨evalNumeral M a, by rw [fin_snoc_evalNumeral]; exact ih ha⟩

end StrictArithmetic

end FirstOrder
