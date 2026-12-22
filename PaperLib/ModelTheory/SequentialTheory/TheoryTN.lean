module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import PaperLib.ModelTheory.Decidability.EffectiveProof
import PaperLib.ModelTheory.SequentialTheory.TarskiRosser
import Mathlib.Computability.Halting
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# Visser's Theory $\mathsf{TN}$, Pure $\Sigma_1$ Bracket Theories, and Essential Undecidability

This module formalizes Visser's finite theory $\mathsf{TN}$ of a number over the signature
`Language.tn` (`(0, \mathsf{S}, +, \cdot, <)`), proves that both `ℕ` and the truncated finite
initial segments `Fin (m + 1)` model `theoryTN`, introduces pure $\Delta_0$-formulas
(`BoundedFormula.IsPureDelta0`) and pure $\Sigma_1$-sentences (`PureSigma1Sentence`), constructs
the bracket theory `σ.bracketTheory := insert σ.bracketAxiom theoryTN` ($[\sigma]$), and proves:

1. If `ℕ ⊨ σ.toSentence`, then `σ.bracketTheory` has a finite model `Fin (m + 1)`.
2. If `¬ (ℕ ⊨ σ.toSentence)`, then `σ.bracketTheory` interprets `FirstOrder.Arithmetic.theoryR`
   along `tnToArithInterp` (and is therefore essentially undecidable whenever satisfiable).
3. Every satisfiable theory interpreting `theoryR` is undecidable and essentially undecidable,
   every unsatisfiable theory trivially interprets any theory, and `theoryR` itself is essentially
   undecidable (`theoryR_isEssentiallyUndecidable`).

## Main declarations

- `FirstOrder.TNFunc`, `FirstOrder.TNRel`, `FirstOrder.Language.tn`,
  `FirstOrder.Language.instComputableLanguageTN`: signature `(0, S, +, *, <)` and computable
  encoding.
- `FirstOrder.Arithmetic.theoryTN`, `FirstOrder.Arithmetic.theoryTN_finite`,
  `FirstOrder.Arithmetic.theoryTN_isRE`, `FirstOrder.Arithmetic.nat_models_theoryTN`,
  `FirstOrder.Arithmetic.finSucc_models_theoryTN`,
  `FirstOrder.Arithmetic.exists_nontrivial_not_models_theoryTN`: axioms of $\mathsf{TN}$, soundness
  on `ℕ` and `Fin (m + 1)`, and a non-model witness on `ℤ`.
- `FirstOrder.Language.BoundedFormula.IsPureDelta0`,
  `FirstOrder.Language.BoundedFormula.IsPureDelta0.substBound_var`,
  `FirstOrder.Arithmetic.PureSigma1Sentence`,
  `FirstOrder.Arithmetic.PureSigma1Sentence.bracketAxiom`,
  `FirstOrder.Arithmetic.PureSigma1Sentence.bracketTheory`,
  `FirstOrder.Arithmetic.realize_isPureDelta0_finSucc_iff`,
  `FirstOrder.Arithmetic.exists_finSucc_models_bracketTheory_of_nat_models`,
  `FirstOrder.Arithmetic.PureSigma1Sentence.nat_models_bracketTheory_iff`: pure $\Delta_0$ and
  pure $\Sigma_1$ syntax, finite initial-segment transfer, and finite models for true pure
  $\Sigma_1$-sentences.
- `FirstOrder.Arithmetic.tnToArithInterp`, `FirstOrder.Arithmetic.tnArithStructure`,
  `FirstOrder.Arithmetic.tnToArithInterp_interprets`,
  `FirstOrder.Arithmetic.tnArithStructure_models_theoryR_of_models_bracketTheory`,
  `FirstOrder.Arithmetic.PureSigma1Sentence.bracketTheory_interpretsVia_theoryR_of_not_nat_models`:
  interpretation of `theoryR` in $[\sigma]$ when $\mathbb{N} \not\models \sigma$.
- `FirstOrder.Language.Theory.isUndecidable_of_isSatisfiable_of_interprets_theoryR`,
  `FirstOrder.Language.Theory.isEssentiallyUndecidable_of_interprets_theoryR`,
  `FirstOrder.Language.Theory.interprets_of_not_isSatisfiable`,
  `FirstOrder.Arithmetic.theoryR_isEssentiallyUndecidable`: essential undecidability transfer and
  essential undecidability of `theoryR`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder

/-! ### 1. Signature `Language.tn` and Computability -/

/-- Function symbols for the language of Visser's theory $\mathsf{TN}$: `0`, `S`, `+`, `*`. -/
inductive TNFunc : ℕ → Type
  /-- The nullary zero constant symbol `0`. -/
  | zero : TNFunc 0
  /-- The unary successor function symbol `S`. -/
  | succ : TNFunc 1
  /-- The binary addition function symbol `+`. -/
  | add : TNFunc 2
  /-- The binary multiplication function symbol `*`. -/
  | mul : TNFunc 2
  deriving DecidableEq

/-- Relation symbols for the language of Visser's theory $\mathsf{TN}$: `<`. -/
inductive TNRel : ℕ → Type
  /-- The binary strict order relation symbol `<`. -/
  | lt : TNRel 2
  deriving DecidableEq

namespace Language

/-- The first-order language `(0, S, +, *, <)` of Visser's theory $\mathsf{TN}$. -/
def tn : Language.{0, 0} where Functions := TNFunc; Relations := TNRel

theorem tn_def : Language.tn = { Functions := TNFunc, Relations := TNRel } := rfl

/-- Explicit equivalence between `Language.tn.Symbols` and `Fin 5`. -/
def tnSymbolsEquiv : Language.tn.Symbols ≃ Fin 5 where
  toFun
    | .inl ⟨0, .zero⟩ => 0 | .inl ⟨1, .succ⟩ => 1 | .inl ⟨2, .add⟩ => 2
    | .inl ⟨2, .mul⟩ => 3 | .inr ⟨2, .lt⟩ => 4
  invFun
    | 0 => .inl ⟨0, TNFunc.zero⟩ | 1 => .inl ⟨1, TNFunc.succ⟩
    | 2 => .inl ⟨2, TNFunc.add⟩ | 3 => .inl ⟨2, TNFunc.mul⟩ | 4 => .inr ⟨2, TNRel.lt⟩
  left_inv
    | .inl ⟨0, .zero⟩ | .inl ⟨1, .succ⟩ | .inl ⟨2, .add⟩
    | .inl ⟨2, .mul⟩ | .inr ⟨2, .lt⟩ => rfl
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

instance instFintypeTNSymbols : Fintype Language.tn.Symbols :=
  Fintype.ofEquiv (Fin 5) tnSymbolsEquiv.symm

@[simp, grind =] theorem card_tn : Language.tn.card = 5 := by
  rw [Language.card, Cardinal.mk_congr tnSymbolsEquiv, Cardinal.mk_fin]; rfl

instance instFintypeTNFunctionsSigma : Fintype (Σ n, Language.tn.Functions n) :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | 0 => ⟨0, TNFunc.zero⟩ | 1 => ⟨1, TNFunc.succ⟩
                   | 2 => ⟨2, TNFunc.add⟩ | 3 => ⟨2, TNFunc.mul⟩
      invFun := fun | ⟨0, .zero⟩ => 0 | ⟨1, .succ⟩ => 1 | ⟨2, .add⟩ => 2 | ⟨2, .mul⟩ => 3
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
      right_inv := fun | ⟨0, .zero⟩ | ⟨1, .succ⟩ | ⟨2, .add⟩ | ⟨2, .mul⟩ => rfl }

instance instFintypeTNRelationsSigma : Fintype (Σ n, Language.tn.Relations n) :=
  Fintype.ofEquiv Unit
    { toFun := fun _ ↦ ⟨2, TNRel.lt⟩, invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, r⟩ ↦ by cases r; rfl }

private lemma primrec_pairBool (a b : ℕ) :
    Primrec fun p : ℕ × ℕ ↦ decide (p.1 = a) && decide (p.2 = b) :=
  Primrec.and.comp (Primrec.eq.decide.comp Primrec.fst (Primrec.const a))
    (Primrec.eq.decide.comp Primrec.snd (Primrec.const b))

/-- Explicit computable `ComputableLanguage` instance for `Language.tn`. -/
instance instComputableLanguageTN : ComputableLanguage Language.tn where
  encodeFunc {n} f := match n, f with | 0, .zero => 0 | 1, .succ => 1 | 2, .add => 2 | 2, .mul => 3
  encodeFunc_injective {n} f₁ f₂ h := by cases f₁ <;> cases f₂ <;> first | rfl | cases h
  encodeRel {n} r := match n, r with | 2, .lt => 0
  encodeRel_injective {n} r₁ r₂ _ := by cases r₁; cases r₂; rfl
  computablePred_funcRange := by
    have hp := Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
      (primrec_pairBool 0 0) (primrec_pairBool 1 1)) (primrec_pairBool 2 2)) (primrec_pairBool 2 3)
    refine (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      ((decide (p.1 = 0) && decide (p.2 = 0)) || (decide (p.1 = 1) && decide (p.2 = 1)) ||
       (decide (p.1 = 2) && decide (p.2 = 2)) || (decide (p.1 = 2) && decide (p.2 = 3))) = true)
      (hp.to_comp.of_eq fun _ ↦ by simp)).of_eq fun ⟨n, c⟩ ↦ ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      exacts [⟨.zero, rfl⟩, ⟨.succ, rfl⟩, ⟨.add, rfl⟩, ⟨.mul, rfl⟩]
    · rintro ⟨f, rfl⟩; cases f <;> simp
  computablePred_relRange := by
    refine (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (decide (p.1 = 2) && decide (p.2 = 0)) = true)
      ((primrec_pairBool 2 0).to_comp.of_eq fun _ ↦ by simp)).of_eq fun ⟨n, c⟩ ↦ ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨.lt, rfl⟩,
      fun ⟨r, hr⟩ ↦ by cases r; exact ⟨rfl, hr.symm⟩⟩

end Language

namespace Arithmetic

open FirstOrder.Language FirstOrder.Language.BoundedFormula

section TNSyntax

/-- Constant term `0` in `Language.tn`. -/
def tnZero {α : Type*} : Language.tn.Term α := Constants.term (L := Language.tn) TNFunc.zero

theorem tnZero_def {α : Type*} :
    (tnZero : Language.tn.Term α) = Constants.term (L := Language.tn) TNFunc.zero := rfl

/-- Successor term `S t` in `Language.tn`. -/
def tnSucc {α : Type*} (t : Language.tn.Term α) : Language.tn.Term α :=
  Term.func (L := Language.tn) TNFunc.succ ![t]

theorem tnSucc_def {α : Type*} (t : Language.tn.Term α) :
    tnSucc t = Term.func (L := Language.tn) TNFunc.succ ![t] := rfl

/-- Addition term `t₁ + t₂` in `Language.tn`. -/
def tnAdd {α : Type*} (t₁ t₂ : Language.tn.Term α) : Language.tn.Term α :=
  Functions.apply₂ (L := Language.tn) TNFunc.add t₁ t₂

theorem tnAdd_def {α : Type*} (t₁ t₂ : Language.tn.Term α) :
    tnAdd t₁ t₂ = Functions.apply₂ (L := Language.tn) TNFunc.add t₁ t₂ := rfl

/-- Multiplication term `t₁ * t₂` in `Language.tn`. -/
def tnMul {α : Type*} (t₁ t₂ : Language.tn.Term α) : Language.tn.Term α :=
  Functions.apply₂ (L := Language.tn) TNFunc.mul t₁ t₂

theorem tnMul_def {α : Type*} (t₁ t₂ : Language.tn.Term α) :
    tnMul t₁ t₂ = Functions.apply₂ (L := Language.tn) TNFunc.mul t₁ t₂ := rfl

/-- Atomic strict-order formula `t₁ < t₂` in `Language.tn`. -/
def tnLt {α : Type*} {k : ℕ} (t₁ t₂ : Language.tn.Term (α ⊕ Fin k)) :
    Language.tn.BoundedFormula α k :=
  Relations.boundedFormula₂ (L := Language.tn) TNRel.lt t₁ t₂

theorem tnLt_def {α : Type*} {k : ℕ} (t₁ t₂ : Language.tn.Term (α ⊕ Fin k)) :
    tnLt t₁ t₂ = Relations.boundedFormula₂ (L := Language.tn) TNRel.lt t₁ t₂ := rfl

/-- Bounded universal quantifier `∀ x < t, φ` in `Language.tn`. -/
def tnBdAllLt {α : Type*} {n : ℕ} (t : Language.tn.Term (α ⊕ Fin n))
    (φ : Language.tn.BoundedFormula α (n + 1)) : Language.tn.BoundedFormula α n :=
  ∀' (tnLt (Term.var (Sum.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ)

theorem tnBdAllLt_def {α : Type*} {n : ℕ} (t : Language.tn.Term (α ⊕ Fin n))
    (φ : Language.tn.BoundedFormula α (n + 1)) :
    tnBdAllLt t φ =
      ∀' (tnLt (Term.var (Sum.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ) :=
  rfl

/-- Bounded existential quantifier `∃ x < t, φ` in `Language.tn`. -/
def tnBdExLt {α : Type*} {n : ℕ} (t : Language.tn.Term (α ⊕ Fin n))
    (φ : Language.tn.BoundedFormula α (n + 1)) : Language.tn.BoundedFormula α n :=
  ∃' (tnLt (Term.var (Sum.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc)) ⊓ φ)

theorem tnBdExLt_def {α : Type*} {n : ℕ} (t : Language.tn.Term (α ⊕ Fin n))
    (φ : Language.tn.BoundedFormula α (n + 1)) :
    tnBdExLt t φ =
      ∃' (tnLt (Term.var (Sum.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc)) ⊓ φ) :=
  rfl

/-- Successor numeral `S^n(0)` in `Language.tn.Term α`. -/
def tnNumeral {α : Type*} : ℕ → Language.tn.Term α
  | 0 => tnZero | n + 1 => tnSucc (tnNumeral n)

@[simp, grind =] theorem tnNumeral_zero {α : Type*} :
    (tnNumeral 0 : Language.tn.Term α) = tnZero := rfl

@[simp, grind =] theorem tnNumeral_succ {α : Type*} (n : ℕ) :
    (tnNumeral (n + 1) : Language.tn.Term α) = tnSucc (tnNumeral n) := rfl

@[simp, grind =] theorem realize_tnZero {α M : Type*} [Language.tn.Structure M] (v : α → M) :
    (tnZero : Language.tn.Term α).realize v =
      Structure.funMap (L := Language.tn) TNFunc.zero ![] := by
  simp only [tnZero, Constants.term]
  exact congrArg (Structure.funMap (L := Language.tn) TNFunc.zero) (Subsingleton.elim _ _)

@[simp, grind =] theorem realize_tnSucc {α M : Type*} [Language.tn.Structure M]
    (t : Language.tn.Term α) (v : α → M) :
    (tnSucc t).realize v = Structure.funMap (L := Language.tn) TNFunc.succ ![t.realize v] := by
  simp only [tnSucc]; exact congrArg _ (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem realize_tnAdd {α M : Type*} [Language.tn.Structure M]
    (t₁ t₂ : Language.tn.Term α) (v : α → M) :
    (tnAdd t₁ t₂).realize v =
      Structure.funMap (L := Language.tn) TNFunc.add ![t₁.realize v, t₂.realize v] := by
  simp only [tnAdd, Functions.apply₂]; exact congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem realize_tnMul {α M : Type*} [Language.tn.Structure M]
    (t₁ t₂ : Language.tn.Term α) (v : α → M) :
    (tnMul t₁ t₂).realize v =
      Structure.funMap (L := Language.tn) TNFunc.mul ![t₁.realize v, t₂.realize v] := by
  simp only [tnMul, Functions.apply₂]; exact congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem realize_tnLt {α M : Type*} [Language.tn.Structure M] {k : ℕ}
    (t₁ t₂ : Language.tn.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (tnLt t₁ t₂).Realize v xs ↔
      Structure.RelMap (L := Language.tn) TNRel.lt
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  simp only [tnLt, Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize]
  exact iff_of_eq (congrArg _ (funext fun i ↦ by fin_cases i <;> rfl))

private lemma sumElim_snoc_castSucc {α M : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) (x : M) :
    Sum.elim v (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
  funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc n (fun _ ↦ M) x xs i

@[simp, grind =] theorem realize_tnBdAllLt {α M : Type*} [Language.tn.Structure M] {n : ℕ}
    (t : Language.tn.Term (α ⊕ Fin n)) (φ : Language.tn.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (tnBdAllLt t φ).Realize v xs ↔
      ∀ x : M, Structure.RelMap (L := Language.tn) TNRel.lt
        ![x, t.realize (Sum.elim v xs)] → φ.Realize v (Fin.snoc xs x) := by
  simp [tnBdAllLt, Term.realize_relabel, sumElim_snoc_castSucc]

@[simp, grind =] theorem realize_tnBdExLt {α M : Type*} [Language.tn.Structure M] {n : ℕ}
    (t : Language.tn.Term (α ⊕ Fin n)) (φ : Language.tn.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (tnBdExLt t φ).Realize v xs ↔
      ∃ x : M, Structure.RelMap (L := Language.tn) TNRel.lt
        ![x, t.realize (Sum.elim v xs)] ∧ φ.Realize v (Fin.snoc xs x) := by
  simp [tnBdExLt, Term.realize_relabel, sumElim_snoc_castSucc]

end TNSyntax

/-! ### 2. Visser's Theory `theoryTN` -/

section TheoryTNAxioms

/-- Axiom `TN1`: `∀ x, ¬ (x < 0)`. -/
def tnAx1 : Language.tn.Sentence := ∀' ∼(tnLt (&0) tnZero)

/-- Axiom `TN2`: `∀ x y z, (x < y ∧ y < z) → x < z`. -/
def tnAx2 : Language.tn.Sentence := ∀' ∀' ∀' ((tnLt (&0) (&1) ⊓ tnLt (&1) (&2)) ⟹ tnLt (&0) (&2))

/-- Axiom `TN3`: `∀ x y, x < y ∨ x = y ∨ y < x`. -/
def tnAx3 : Language.tn.Sentence := ∀' ∀' (tnLt (&0) (&1) ⊔ (&0 =' &1) ⊔ tnLt (&1) (&0))

/-- Axiom `TN4`: `∀ x, x = 0 ∨ ∃ y, x = S y`. -/
def tnAx4 : Language.tn.Sentence := ∀' ((&0 =' tnZero) ⊔ ∃' (&0 =' tnSucc (&1)))

/-- Axiom `TN5`: `∀ x, ¬ (S x < x)`. -/
def tnAx5 : Language.tn.Sentence := ∀' ∼(tnLt (tnSucc (&0)) (&0))

/-- Axiom `TN6`: `∀ x y, x < y → (x < S x ∧ ¬ (y < S x))`. -/
def tnAx6 : Language.tn.Sentence :=
  ∀' ∀' (tnLt (&0) (&1) ⟹ (tnLt (&0) (tnSucc (&0)) ⊓ ∼(tnLt (&1) (tnSucc (&0)))))

/-- Axiom `TN7`: `∀ x, x + 0 = x`. -/
def tnAx7 : Language.tn.Sentence := ∀' (tnAdd (&0) tnZero =' &0)

/-- Axiom `TN8`: `∀ x y, x + S y = S (x + y)`. -/
def tnAx8 : Language.tn.Sentence := ∀' ∀' (tnAdd (&0) (tnSucc (&1)) =' tnSucc (tnAdd (&0) (&1)))

/-- Axiom `TN9`: `∀ x, x * 0 = 0`. -/
def tnAx9 : Language.tn.Sentence := ∀' (tnMul (&0) tnZero =' tnZero)

/-- Axiom `TN10`: `∀ x y, x * S y = x * y + x`. -/
def tnAx10 : Language.tn.Sentence :=
  ∀' ∀' (tnMul (&0) (tnSucc (&1)) =' tnAdd (tnMul (&0) (&1)) (&0))

/-- Visser's finite theory `theoryTN` ($\mathsf{TN}$) of a number, consisting of `TN1`–`TN10`. -/
def theoryTN : Language.tn.Theory :=
  {tnAx1, tnAx2, tnAx3, tnAx4, tnAx5, tnAx6, tnAx7, tnAx8, tnAx9, tnAx10}

theorem theoryTN_def :
    theoryTN = {tnAx1, tnAx2, tnAx3, tnAx4, tnAx5, tnAx6, tnAx7, tnAx8, tnAx9, tnAx10} := rfl

theorem theoryTN_finite : theoryTN.Finite := by
  rw [theoryTN_def]; simp only [Set.finite_insert, Set.finite_singleton]

theorem theoryTN_isRE : theoryTN.IsRE := Theory.IsRE.of_finite theoryTN_finite

end TheoryTNAxioms

/-! ### 3. Standard Model `ℕ`, Finite Models `Fin (m + 1)`, and Non-Model Witness -/

section ModelsOfTN

private lemma snoc1_0 {α : Type*} (a : α) :
    @Fin.snoc 0 (fun _ ↦ α) default a 0 = a := rfl

private lemma snoc2_0 {α : Type*} (a b : α) :
    @Fin.snoc 1 (fun _ ↦ α) (@Fin.snoc 0 (fun _ ↦ α) default a) b 0 = a := rfl

private lemma snoc2_1 {α : Type*} (a b : α) :
    @Fin.snoc 1 (fun _ ↦ α) (@Fin.snoc 0 (fun _ ↦ α) default a) b 1 = b := rfl

/-- Standard `Language.tn.Structure` on `ℕ`. -/
@[instance_reducible]
instance instTNStructureNat : Language.tn.Structure ℕ where
  funMap {n} f := match n, f with
    | 0, .zero => fun _ ↦ 0 | 1, .succ => fun x ↦ x 0 + 1
    | 2, .add => fun x ↦ x 0 + x 1 | 2, .mul => fun x ↦ x 0 * x 1
  RelMap {n} r := match n, r with | 2, .lt => fun x ↦ x 0 < x 1

@[simp, grind =] theorem funMap_tn_nat_zero (x : Fin 0 → ℕ) :
    Structure.funMap (L := Language.tn) TNFunc.zero x = 0 := rfl

@[simp, grind =] theorem funMap_tn_nat_succ (x : Fin 1 → ℕ) :
    Structure.funMap (L := Language.tn) TNFunc.succ x = x 0 + 1 := rfl

@[simp, grind =] theorem funMap_tn_nat_add (x : Fin 2 → ℕ) :
    Structure.funMap (L := Language.tn) TNFunc.add x = x 0 + x 1 := rfl

@[simp, grind =] theorem funMap_tn_nat_mul (x : Fin 2 → ℕ) :
    Structure.funMap (L := Language.tn) TNFunc.mul x = x 0 * x 1 := rfl

@[simp, grind =] theorem relMap_tn_nat_lt (x : Fin 2 → ℕ) :
    Structure.RelMap (L := Language.tn) TNRel.lt x ↔ x 0 < x 1 := Iff.rfl

@[simp, grind =] theorem realize_tnNumeral_nat {α : Type*} (n : ℕ) (v : α → ℕ) :
    (tnNumeral n : Language.tn.Term α).realize v = n := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- The standard natural numbers `ℕ` model Visser's theory `theoryTN`. -/
instance nat_models_theoryTN : ℕ ⊨ theoryTN := by
  rw [theoryTN_def, Theory.model_iff]
  rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [tnAx1, Sentence.Realize, Formula.Realize, snoc1_0]
  · simpa [tnAx2, Sentence.Realize, Formula.Realize, snoc1_0] using fun _ _ _ h1 h2 ↦ h1.trans h2
  · simp only [tnAx3, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_tnLt,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1, relMap_tn_nat_lt,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    intro x y; rcases lt_trichotomy x y with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · simp only [tnAx4, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex,
      realize_tnZero, realize_tnSucc, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      snoc1_0, snoc2_1, funMap_tn_nat_zero, funMap_tn_nat_succ, Matrix.cons_val_zero]
    intro x; cases x with | zero => exact Or.inl rfl | succ k => exact Or.inr ⟨k, rfl⟩
  · simp [tnAx5, Sentence.Realize, Formula.Realize, snoc1_0]
  · simp [tnAx6, Sentence.Realize, Formula.Realize, snoc1_0]
  · simp [tnAx7, Sentence.Realize, Formula.Realize, snoc1_0]
  · simp [tnAx8, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1, Nat.add_assoc]
  · simp [tnAx9, Sentence.Realize, Formula.Realize, snoc1_0]
  · simp [tnAx10, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1, Nat.mul_succ]

/-- Truncated `Language.tn.Structure` on `Fin (m + 1)`. -/
@[instance_reducible]
instance instTNStructureFinSucc (m : ℕ) : Language.tn.Structure (Fin (m + 1)) where
  funMap {n} f := match n, f with
    | 0, .zero => fun _ ↦ ⟨0, Nat.succ_pos m⟩
    | 1, .succ => fun x ↦ ⟨min m ((x 0).val + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    | 2, .add => fun x ↦ ⟨min m ((x 0).val + (x 1).val), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    | 2, .mul => fun x ↦ ⟨min m ((x 0).val * (x 1).val), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  RelMap {n} r := match n, r with | 2, .lt => fun x ↦ (x 0).val < (x 1).val

@[simp, grind =] theorem funMap_tn_finSucc_zero (m : ℕ) (x : Fin 0 → Fin (m + 1)) :
    Structure.funMap (L := Language.tn) TNFunc.zero x = ⟨0, Nat.succ_pos m⟩ := rfl

@[simp, grind =] theorem funMap_tn_finSucc_succ (m : ℕ) (x : Fin 1 → Fin (m + 1)) :
    Structure.funMap (L := Language.tn) TNFunc.succ x =
      ⟨min m ((x 0).val + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

@[simp, grind =] theorem funMap_tn_finSucc_add (m : ℕ) (x : Fin 2 → Fin (m + 1)) :
    Structure.funMap (L := Language.tn) TNFunc.add x =
      ⟨min m ((x 0).val + (x 1).val), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

@[simp, grind =] theorem funMap_tn_finSucc_mul (m : ℕ) (x : Fin 2 → Fin (m + 1)) :
    Structure.funMap (L := Language.tn) TNFunc.mul x =
      ⟨min m ((x 0).val * (x 1).val), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

@[simp, grind =] theorem relMap_tn_finSucc_lt (m : ℕ) (x : Fin 2 → Fin (m + 1)) :
    Structure.RelMap (L := Language.tn) TNRel.lt x ↔ (x 0).val < (x 1).val := Iff.rfl

/-- Every finite initial segment `Fin (m + 1)` with truncated operations models `theoryTN`. -/
instance finSucc_models_theoryTN (m : ℕ) : Fin (m + 1) ⊨ theoryTN := by
  rw [theoryTN_def, Theory.model_iff]
  rintro σ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [tnAx1, Sentence.Realize, Formula.Realize, snoc1_0]
  · simpa [tnAx2, Sentence.Realize, Formula.Realize, snoc1_0] using fun _ _ _ h1 h2 ↦ h1.trans h2
  · simp only [tnAx3, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_tnLt,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1,
      relMap_tn_finSucc_lt, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro x y; rcases lt_trichotomy x.val y.val with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Fin.ext h))
    · exact Or.inr h
  · simp only [tnAx4, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex,
      realize_tnZero, realize_tnSucc, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      snoc1_0, snoc2_1, funMap_tn_finSucc_zero, funMap_tn_finSucc_succ, Matrix.cons_val_zero]
    intro x; rcases eq_or_ne x.val 0 with h0 | hne
    · exact Or.inl (Fin.ext h0)
    · refine Or.inr ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
      change x.val = min m (x.val - 1 + 1); have hx : x.val ≤ m := Nat.lt_succ_iff.mp x.isLt; omega
  · simpa [tnAx5, Sentence.Realize, Formula.Realize, snoc1_0] using fun x : Fin (m + 1) ↦ by
      have hx : x.val ≤ m := Nat.lt_succ_iff.mp x.isLt; omega
  · simp only [tnAx6, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      realize_tnLt, realize_tnSucc, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      snoc2_0, snoc2_1, relMap_tn_finSucc_lt, funMap_tn_finSucc_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    intro x y hxy; have hy : y.val ≤ m := Nat.lt_succ_iff.mp y.isLt; omega
  · simpa [tnAx7, Sentence.Realize, Formula.Realize, snoc1_0, Fin.ext_iff] using
      fun x : Fin (m + 1) ↦ by have hx : x.val ≤ m := Nat.lt_succ_iff.mp x.isLt; omega
  · simpa [tnAx8, Sentence.Realize, Formula.Realize, snoc1_0, snoc2_1, Fin.ext_iff] using
      fun x y : Fin (m + 1) ↦ by
        have hx : x.val ≤ m := Nat.lt_succ_iff.mp x.isLt
        have hy : y.val ≤ m := Nat.lt_succ_iff.mp y.isLt; omega
  · simp [tnAx9, Sentence.Realize, Formula.Realize, snoc1_0]
  · simp only [tnAx10, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_bdEqual, realize_tnMul, realize_tnAdd, realize_tnSucc,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1,
      funMap_tn_finSucc_mul, funMap_tn_finSucc_add, funMap_tn_finSucc_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    intro x y; apply Fin.ext
    change min m (x.val * min m (y.val + 1)) = min m (min m (x.val * y.val) + x.val)
    have hx : x.val ≤ m := Nat.lt_succ_iff.mp x.isLt
    have hy : y.val ≤ m := Nat.lt_succ_iff.mp y.isLt
    rcases eq_or_ne x.val 0 with hx0 | hxpos
    · simp [hx0]
    · by_cases hym : y.val < m
      · rw [min_eq_right (Nat.succ_le_of_lt hym), Nat.mul_succ]
        by_cases hxy : x.val * y.val ≤ m
        · rw [min_eq_right hxy]
        · rw [min_eq_left (Nat.le_of_not_ge hxy), min_eq_left (by omega), min_eq_left (by omega)]
      · have hym_eq : y.val = m := by omega
        rw [hym_eq, min_eq_left (Nat.le_succ m)]
        have hxm : m ≤ x.val * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hxpos)
        simp [min_eq_left hxm]

/-- Non-model witness: `ℤ` with standard arithmetic refutes `theoryTN` (`-1 < 0`). -/
theorem exists_nontrivial_not_models_theoryTN :
    ∃ (M : Type) (_ : Nontrivial M) (S : Language.tn.Structure M),
      ¬ @Theory.Model Language.tn M S theoryTN := by
  let S : Language.tn.Structure ℤ :=
    { funMap := fun {n} f ↦ match n, f with
        | 0, .zero => fun _ ↦ 0 | 1, .succ => fun x ↦ x 0 + 1
        | 2, .add => fun x ↦ x 0 + x 1 | 2, .mul => fun x ↦ x 0 * x 1
      RelMap := fun {n} r ↦ match n, r with | 2, .lt => fun x ↦ x 0 < x 1 }
  refine ⟨ℤ, inferInstance, S, fun h ↦ ?_⟩
  have h1 : @Sentence.Realize Language.tn ℤ S tnAx1 :=
    @Theory.realize_sentence_of_mem Language.tn ℤ S theoryTN h tnAx1 (Set.mem_insert _ _)
  simp only [tnAx1, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, realize_tnLt, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    realize_tnZero, snoc1_0] at h1
  exact h1 (-1) (by change (-1 : ℤ) < 0; decide)

end ModelsOfTN

end Arithmetic

/-! ### 4. Pure $\Delta_0$ Formulas, Pure $\Sigma_1$ Sentences, and Bracket Theory $[\sigma]$ -/

namespace Language.BoundedFormula

open FirstOrder.Arithmetic

/-- Pure $\Delta_0$-formulas over `Language.tn`: all bounding terms are variables, and all term
occurrences appear only in variable atoms `x = y`, `x < y` or pure equations `S x = y`,
`x + y = z`, `x * y = z`. -/
inductive IsPureDelta0 {α : Type*} : ∀ {k : ℕ}, Language.tn.BoundedFormula α k → Prop
  | falsum {k : ℕ} : IsPureDelta0 (BoundedFormula.falsum : Language.tn.BoundedFormula α k)
  | varEq {k : ℕ} (x y : α ⊕ Fin k) :
      IsPureDelta0 (Term.var x =' Term.var y : Language.tn.BoundedFormula α k)
  | varLt {k : ℕ} (x y : α ⊕ Fin k) :
      IsPureDelta0 (tnLt (Term.var x) (Term.var y) : Language.tn.BoundedFormula α k)
  | succEq {k : ℕ} (x y : α ⊕ Fin k) :
      IsPureDelta0 (tnSucc (Term.var x) =' Term.var y : Language.tn.BoundedFormula α k)
  | addEq {k : ℕ} (x y z : α ⊕ Fin k) :
      IsPureDelta0 (tnAdd (Term.var x) (Term.var y) =' Term.var z :
        Language.tn.BoundedFormula α k)
  | mulEq {k : ℕ} (x y z : α ⊕ Fin k) :
      IsPureDelta0 (tnMul (Term.var x) (Term.var y) =' Term.var z :
        Language.tn.BoundedFormula α k)
  | imp {k : ℕ} {φ₁ φ₂ : Language.tn.BoundedFormula α k} :
      IsPureDelta0 φ₁ → IsPureDelta0 φ₂ → IsPureDelta0 (φ₁.imp φ₂)
  | bdAllLt {k : ℕ} (b : α ⊕ Fin k) {φ : Language.tn.BoundedFormula α (k + 1)} :
      IsPureDelta0 φ → IsPureDelta0 (tnBdAllLt (Term.var b) φ)
  | bdExLt {k : ℕ} (b : α ⊕ Fin k) {φ : Language.tn.BoundedFormula α (k + 1)} :
      IsPureDelta0 φ → IsPureDelta0 (tnBdExLt (Term.var b) φ)

section IsPureDelta0Closure
variable {α : Type*} {k : ℕ}

theorem IsPureDelta0.not {φ : Language.tn.BoundedFormula α k} (h : φ.IsPureDelta0) :
    (∼φ).IsPureDelta0 := h.imp .falsum

@[simp] theorem isPureDelta0_top : (⊤ : Language.tn.BoundedFormula α k).IsPureDelta0 :=
  IsPureDelta0.falsum.not

theorem IsPureDelta0.sup {φ₁ φ₂ : Language.tn.BoundedFormula α k}
    (h₁ : φ₁.IsPureDelta0) (h₂ : φ₂.IsPureDelta0) : (φ₁ ⊔ φ₂).IsPureDelta0 := h₁.not.imp h₂

theorem IsPureDelta0.inf {φ₁ φ₂ : Language.tn.BoundedFormula α k}
    (h₁ : φ₁.IsPureDelta0) (h₂ : φ₂.IsPureDelta0) : (φ₁ ⊓ φ₂).IsPureDelta0 :=
  (h₁.imp h₂.not).not

theorem IsPureDelta0.iff {φ₁ φ₂ : Language.tn.BoundedFormula α k}
    (h₁ : φ₁.IsPureDelta0) (h₂ : φ₂.IsPureDelta0) : (φ₁.iff φ₂).IsPureDelta0 :=
  (h₁.imp h₂).inf (h₂.imp h₁)

private lemma subst_var_elim {m : ℕ} (f : Fin k → α ⊕ Fin m) (x : α ⊕ Fin k) :
    (Term.var x : Language.tn.Term (α ⊕ Fin k)).subst
        (Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ Term.var (f i))) =
      Term.var (Sum.elim Sum.inl f x) := by rcases x with a | i <;> rfl

private lemma substBound_rel_eq {L : Language} {α : Type*} {k m n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term (α ⊕ Fin k))
    (σ : Fin k → L.Term (α ⊕ Fin m)) :
    (BoundedFormula.rel R ts).substBound σ =
      BoundedFormula.rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) :=
  rfl

private lemma substBound_tnLt_eq {α : Type*} {k m : ℕ}
    (t₁ t₂ : Language.tn.Term (α ⊕ Fin k)) (σ : Fin k → Language.tn.Term (α ⊕ Fin m)) :
    (tnLt t₁ t₂).substBound σ =
      tnLt (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  have h := substBound_rel_eq (L := Language.tn) TNRel.lt ![t₁, t₂] σ
  refine h.trans ?_
  dsimp only [tnLt_def, Relations.boundedFormula₂, Relations.boundedFormula]
  congr 1; ext i; fin_cases i <;> rfl

private lemma substBound_imp_eq {L : Language} {α : Type*} {k m : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α k) (σ : Fin k → L.Term (α ⊕ Fin m)) :
    (φ₁.imp φ₂).substBound σ = (φ₁.substBound σ).imp (φ₂.substBound σ) := rfl

private lemma substBound_inf_eq {L : Language} {α : Type*} {k m : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α k) (σ : Fin k → L.Term (α ⊕ Fin m)) :
    (φ₁ ⊓ φ₂).substBound σ = (φ₁.substBound σ) ⊓ (φ₂.substBound σ) := rfl

private lemma substBound_all_eq {L : Language} {α : Type*} {k m : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (σ : Fin k → L.Term (α ⊕ Fin m)) :
    φ.all.substBound σ =
      (φ.substBound
        (Fin.snoc (fun i : Fin k ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).all := rfl

private lemma substBound_ex_eq {L : Language} {α : Type*} {k m : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (σ : Fin k → L.Term (α ⊕ Fin m)) :
    φ.ex.substBound σ =
      (φ.substBound
        (Fin.snoc (fun i : Fin k ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).ex := rfl

private lemma substBound_bdLt_aux {m : ℕ} (f : Fin k → α ⊕ Fin m) (b : α ⊕ Fin k) :
    let f' : Fin (k + 1) → α ⊕ Fin (m + 1) :=
      Fin.snoc (fun i ↦ Sum.map id Fin.castSucc (f i)) (Sum.inr (Fin.last m))
    (Fin.snoc (fun i : Fin k ↦
        ((Term.var (f i) : Language.tn.Term _).relabel (Sum.map id Fin.castSucc)))
        (Term.var (Sum.inr (Fin.last m)) : Language.tn.Term _) =
      fun i ↦ (Term.var (f' i) : Language.tn.Term _)) ∧
    ((tnLt (Term.var (Sum.inr (Fin.last k)))
        ((Term.var b).relabel (Sum.map id Fin.castSucc))).substBound (fun i ↦ Term.var (f' i)) =
      tnLt (Term.var (Sum.inr (Fin.last m)))
        ((Term.var (Sum.elim Sum.inl f b)).relabel (Sum.map id Fin.castSucc))) := by
  intro f'
  refine ⟨by ext i; exact Fin.lastCases (by simp [f']) (fun j ↦ by simp [f']) i, ?_⟩
  rw [substBound_tnLt_eq]
  congr 1
  · simp [f']
  · rcases b with a | j <;> simp [f']

/-- Variable-to-variable bound substitution preserves `IsPureDelta0`. -/
theorem IsPureDelta0.substBound_var {φ : Language.tn.BoundedFormula α k} (hφ : φ.IsPureDelta0) :
    ∀ {m : ℕ} (f : Fin k → α ⊕ Fin m),
      (φ.substBound (fun i ↦ Term.var (f i))).IsPureDelta0 := by
  induction hφ with
  | falsum => intro _ _; exact .falsum
  | varEq x y =>
    intro m f
    change BoundedFormula.equal ((Term.var x).subst _) ((Term.var y).subst _) |>.IsPureDelta0
    rw [subst_var_elim, subst_var_elim]; exact .varEq _ _
  | varLt x y =>
    intro m f
    have hlt : (tnLt (Term.var x) (Term.var y)).substBound (fun i ↦ Term.var (f i)) =
        tnLt (Term.var (Sum.elim Sum.inl f x)) (Term.var (Sum.elim Sum.inl f y)) := by
      rw [substBound_tnLt_eq, subst_var_elim, subst_var_elim]
    rw [hlt]; exact .varLt _ _
  | succEq x y =>
    intro m f
    change BoundedFormula.equal ((tnSucc (Term.var x)).subst _)
      ((Term.var y).subst _) |>.IsPureDelta0
    have hs : (tnSucc (Term.var x)).subst
        (Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ Term.var (f i))) =
        tnSucc (Term.var (Sum.elim Sum.inl f x)) := by
      simp only [tnSucc, Term.subst]; congr 1; ext i; fin_cases i; exact subst_var_elim f x
    rw [subst_var_elim, hs]; exact .succEq _ _
  | addEq x y z =>
    intro m f
    change BoundedFormula.equal ((tnAdd (Term.var x) (Term.var y)).subst _)
      ((Term.var z).subst _) |>.IsPureDelta0
    have ha : (tnAdd (Term.var x) (Term.var y)).subst
        (Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ Term.var (f i))) =
        tnAdd (Term.var (Sum.elim Sum.inl f x)) (Term.var (Sum.elim Sum.inl f y)) := by
      simp only [tnAdd, Functions.apply₂, Term.subst]
      congr 1; ext i; fin_cases i <;> exact subst_var_elim f _
    rw [subst_var_elim, ha]; exact .addEq _ _ _
  | mulEq x y z =>
    intro m f
    change BoundedFormula.equal ((tnMul (Term.var x) (Term.var y)).subst _)
      ((Term.var z).subst _) |>.IsPureDelta0
    have hm : (tnMul (Term.var x) (Term.var y)).subst
        (Sum.elim (Term.var ∘ Sum.inl) (fun i ↦ Term.var (f i))) =
        tnMul (Term.var (Sum.elim Sum.inl f x)) (Term.var (Sum.elim Sum.inl f y)) := by
      simp only [tnMul, Functions.apply₂, Term.subst]
      congr 1; ext i; fin_cases i <;> exact subst_var_elim f _
    rw [subst_var_elim, hm]; exact .mulEq _ _ _
  | imp _ _ ih₁ ih₂ => intro _ f; exact (ih₁ f).imp (ih₂ f)
  | @bdAllLt k b ψ _ ih =>
    intro m f; obtain ⟨hsnoc, hlt⟩ := substBound_bdLt_aux f b
    let f' : Fin (k + 1) → α ⊕ Fin (m + 1) :=
      Fin.snoc (fun i ↦ Sum.map id Fin.castSucc (f i)) (Sum.inr (Fin.last m))
    have hbd : (tnBdAllLt (Term.var b) ψ).substBound (fun i ↦ Term.var (f i)) =
        tnBdAllLt (Term.var (Sum.elim Sum.inl f b))
          (ψ.substBound (fun i ↦ Term.var (f' i))) := by
      rw [tnBdAllLt, substBound_all_eq, substBound_imp_eq, hsnoc, hlt]; rfl
    rw [hbd]; exact .bdAllLt _ (ih f')
  | @bdExLt k b ψ _ ih =>
    intro m f; obtain ⟨hsnoc, hlt⟩ := substBound_bdLt_aux f b
    let f' : Fin (k + 1) → α ⊕ Fin (m + 1) :=
      Fin.snoc (fun i ↦ Sum.map id Fin.castSucc (f i)) (Sum.inr (Fin.last m))
    have hbd : (tnBdExLt (Term.var b) ψ).substBound (fun i ↦ Term.var (f i)) =
        tnBdExLt (Term.var (Sum.elim Sum.inl f b))
          (ψ.substBound (fun i ↦ Term.var (f' i))) := by
      rw [tnBdExLt, substBound_ex_eq, substBound_inf_eq, hsnoc, hlt]; rfl
    rw [hbd]; exact .bdExLt _ (ih f')

end IsPureDelta0Closure

end Language.BoundedFormula

namespace Arithmetic

open FirstOrder.Language FirstOrder.Language.BoundedFormula

/-- A pure $\Sigma_1$-sentence $\exists y_0 \dots y_{k-1}\, \sigma_0(\vec{y})$ in `Language.tn`. -/
structure PureSigma1Sentence where
  /-- Number of leading existential quantifiers. -/
  arity : ℕ
  /-- Pure $\Delta_0$ matrix formula. -/
  body : Language.tn.BoundedFormula Empty arity
  /-- Proof that `body` is a pure $\Delta_0$-formula. -/
  isPure : body.IsPureDelta0

/-- Converts a `PureSigma1Sentence` to its closed `Language.tn.Sentence`. -/
def PureSigma1Sentence.toSentence (σ : PureSigma1Sentence) : Language.tn.Sentence := σ.body.exs

theorem PureSigma1Sentence.toSentence_def (σ : PureSigma1Sentence) :
    σ.toSentence = σ.body.exs := rfl

@[simp, grind =] theorem PureSigma1Sentence.realize_toSentence_iff {M : Type*}
    [Language.tn.Structure M] (σ : PureSigma1Sentence) :
    (M ⊨ σ.toSentence) ↔ ∃ ys : Fin σ.arity → M, σ.body.Realize Empty.elim ys := by
  rw [PureSigma1Sentence.toSentence_def, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim]
  change Formula.Realize σ.body.exs Empty.elim ↔ _; exact BoundedFormula.realize_exs

/-- Prepends `k` existential quantifiers `∃ y_i < v₀` to `φ : BoundedFormula Empty (k + 1)`. -/
def tnBdExLtZeroPrefix :
    ∀ {k : ℕ}, Language.tn.BoundedFormula Empty (k + 1) → Language.tn.BoundedFormula Empty 1
  | 0, φ => φ
  | _ + 1, φ => tnBdExLtZeroPrefix (tnBdExLt (&0) φ)

private lemma fin_snoc_cons {M : Type*} {k : ℕ} (x : M) (ys : Fin k → M) (y : M) :
    (@Fin.snoc (k + 1) (fun _ ↦ M) (Fin.cons x ys) y) =
      Fin.cons x (@Fin.snoc k (fun _ ↦ M) ys y) := by
  ext i; refine Fin.lastCases (by simp) (Fin.cases (by simp) fun r ↦ ?_) i
  rw [Fin.snoc_castSucc, Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]

private lemma fin_cons_zero {M : Type*} (x : M) (ys : Fin 0 → M) :
    Fin.cons x ys = ![x] := by ext i; fin_cases i; rfl

@[simp, grind =] theorem realize_tnBdExLtZeroPrefix {M : Type*} [Language.tn.Structure M] :
    ∀ {k : ℕ} (φ : Language.tn.BoundedFormula Empty (k + 1)) (x : M),
      (tnBdExLtZeroPrefix φ).Realize Empty.elim ![x] ↔
        ∃ ys : Fin k → M,
          (∀ i : Fin k, Structure.RelMap (L := Language.tn) TNRel.lt ![ys i, x]) ∧
          φ.Realize Empty.elim (Fin.cons x ys)
  | 0, φ, x => by simp [tnBdExLtZeroPrefix, fin_cons_zero]
  | k + 1, φ, x => by
    rw [tnBdExLtZeroPrefix, realize_tnBdExLtZeroPrefix (tnBdExLt (&0) φ) x]
    simp only [realize_tnBdExLt]; constructor
    · rintro ⟨ys, hlt, hy, hly, hφ⟩
      refine ⟨Fin.snoc ys hy, Fin.lastCases (by simpa using hly) (fun j ↦ by simp [hlt j]), ?_⟩
      rwa [← fin_snoc_cons]
    · rintro ⟨ys, hlt, hφ⟩
      refine ⟨Fin.init ys, fun i ↦ hlt i.castSucc, ys (Fin.last k), hlt (Fin.last k), ?_⟩
      rwa [fin_snoc_cons, Fin.snoc_init_self]

/-- Bracket sentence `∃ x, ∃ y₀ < x, ..., ∃ y_{k-1} < x, σ₀(y)`. -/
def PureSigma1Sentence.bracketAxiom (σ : PureSigma1Sentence) : Language.tn.Sentence :=
  ∃' (tnBdExLtZeroPrefix (σ.body.liftAt 1 0))

theorem PureSigma1Sentence.bracketAxiom_def (σ : PureSigma1Sentence) :
    σ.bracketAxiom = ∃' (tnBdExLtZeroPrefix (σ.body.liftAt 1 0)) := rfl

@[simp, grind =] theorem PureSigma1Sentence.realize_bracketAxiom_iff {M : Type*}
    [Language.tn.Structure M] (σ : PureSigma1Sentence) :
    (M ⊨ σ.bracketAxiom) ↔
      ∃ x : M, ∃ ys : Fin σ.arity → M,
        (∀ i : Fin σ.arity, Structure.RelMap (L := Language.tn) TNRel.lt ![ys i, x]) ∧
        σ.body.Realize Empty.elim ys := by
  simp only [PureSigma1Sentence.bracketAxiom_def, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_ex]
  refine exists_congr fun x ↦ ?_
  rw [show Fin.snoc (default : Fin 0 → M) x = ![x] by ext i; fin_cases i; rfl,
    realize_tnBdExLtZeroPrefix]
  refine exists_congr fun ys ↦ and_congr_right fun _ ↦ ?_
  rw [BoundedFormula.realize_liftAt (Nat.zero_le _)]
  exact iff_of_eq (congrArg (σ.body.Realize Empty.elim) (funext fun i ↦ by simp))

/-- Bracket theory $[\sigma] := \mathsf{TN} + \exists x\,\exists \vec{y} < x\,\sigma_0(\vec{y})$. -/
def PureSigma1Sentence.bracketTheory (σ : PureSigma1Sentence) : Language.tn.Theory :=
  insert σ.bracketAxiom theoryTN

theorem PureSigma1Sentence.bracketTheory_def (σ : PureSigma1Sentence) :
    σ.bracketTheory = insert σ.bracketAxiom theoryTN := rfl

theorem PureSigma1Sentence.bracketTheory_finite (σ : PureSigma1Sentence) :
    σ.bracketTheory.Finite := theoryTN_finite.insert σ.bracketAxiom

theorem PureSigma1Sentence.bracketTheory_isRE (σ : PureSigma1Sentence) :
    σ.bracketTheory.IsRE := Theory.IsRE.of_finite σ.bracketTheory_finite

end Arithmetic

/-! ### 5. Interpreting `theoryR` in `σ.bracketTheory` When `σ` Is False -/

namespace Arithmetic

open FirstOrder.Language FirstOrder.Language.BoundedFormula

/-- Explicit syntactic interpretation `tnToArithInterp` of `Language.arithmetic` inside
`Language.tn` (`1 := S 0` and `x ≤ y ↔ x < y ∨ x = y`). -/
def tnToArithInterp : Language.tn.SyntacticInterpretation Language.arithmetic where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula {m} f := match m, f with
    | 0, .inl .zero => tnZero =' Term.var (Sum.inl (Sum.inr 0))
    | 0, .inl .one => tnSucc tnZero =' Term.var (Sum.inl (Sum.inr 0))
    | 2, .inl .add =>
        tnAdd (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
          Term.var (Sum.inl (Sum.inr 0))
    | 2, .inl .mul =>
        tnMul (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inl 1))) ='
          Term.var (Sum.inl (Sum.inr 0))
    | _, .inr f => f.elim
  relFormula {m} R := match m, R with
    | _, .inl r => r.elim
    | 2, .inr .le => tnLt (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)) ⊔
        (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1))

/-- `Language.arithmetic.Structure` on `M` induced by `tnToArithInterp`. -/
@[instance_reducible]
def tnArithStructure (M : Type*) [Language.tn.Structure M] : Language.arithmetic.Structure M where
  funMap {n} f := match n, f with
    | 0, .inl .zero => fun _ ↦ Structure.funMap (L := Language.tn) TNFunc.zero ![]
    | 0, .inl .one => fun _ ↦
        Structure.funMap (L := Language.tn) TNFunc.succ
          ![Structure.funMap (L := Language.tn) TNFunc.zero ![] ]
    | 2, .inl .add => fun x ↦ Structure.funMap (L := Language.tn) TNFunc.add x
    | 2, .inl .mul => fun x ↦ Structure.funMap (L := Language.tn) TNFunc.mul x
    | _, .inr f => f.elim
  RelMap {n} R := match n, R with
    | _, .inl r => r.elim
    | 2, .inr .le => fun x ↦ Structure.RelMap (L := Language.tn) TNRel.lt x ∨ x 0 = x 1

/-- For every `Language.tn.Structure M`, `tnToArithInterp` interprets `(M, tnArithStructure M)`
inside `M` along `_root_.id`. -/
theorem tnToArithInterp_interprets (M : Type*) [Language.tn.Structure M] :
    @SyntacticInterpretation.Interprets Language.tn Language.arithmetic tnToArithInterp
      M _ M (tnArithStructure M) _root_.id := by
  let _ : Language.arithmetic.Structure M := tnArithStructure M
  refine ⟨fun b ↦ ⟨b, by simp [tnToArithInterp], rfl⟩, ?_, ?_, ?_⟩
  · intro a₁ a₂ _ _; simp [tnToArithInterp, Term.realize_var]; rfl
  · intro m f zs y _ _; rcases f with f | f
    · have hzs2 : ∀ (ws : Fin 2 → M), (_root_.id ∘ ws) = ![ws 0, ws 1] := fun ws ↦ by
        ext i; fin_cases i <;> rfl
      cases f with
      | zero | one => simp [tnToArithInterp, Structure.funMap]
      | add =>
        simp only [tnToArithInterp, BoundedFormula.realize_bdEqual, realize_tnAdd, Term.realize_var,
          Sum.elim_inl, Sum.elim_inr]
        exact iff_of_eq (congrArg (· = y) (congrArg (Structure.funMap (L := Language.tn) TNFunc.add)
          (hzs2 zs).symm))
      | mul =>
        simp only [tnToArithInterp, BoundedFormula.realize_bdEqual, realize_tnMul, Term.realize_var,
          Sum.elim_inl, Sum.elim_inr]
        exact iff_of_eq (congrArg (· = y) (congrArg (Structure.funMap (L := Language.tn) TNFunc.mul)
          (hzs2 zs).symm))
    · exact f.elim
  · intro m R zs _; rcases R with r | r; · exact r.elim
    cases r; have hzs2 : (_root_.id ∘ zs) = ![zs 0, zs 1] := by ext i; fin_cases i <;> rfl
    simp only [tnToArithInterp, BoundedFormula.realize_sup, realize_tnLt,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl]
    exact iff_of_eq (congrArg (· ∨ zs 0 = zs 1)
      (congrArg (Structure.RelMap (L := Language.tn) TNRel.lt) hzs2.symm))

section TNTheoryProperties

private def tnZeroM (M : Type*) [Language.tn.Structure M] : M :=
  Structure.funMap (L := Language.tn) TNFunc.zero ![]

private def tnSuccM {M : Type*} [Language.tn.Structure M] (x : M) : M :=
  Structure.funMap (L := Language.tn) TNFunc.succ ![x]

private def tnAddM {M : Type*} [Language.tn.Structure M] (x y : M) : M :=
  Structure.funMap (L := Language.tn) TNFunc.add ![x, y]

private def tnMulM {M : Type*} [Language.tn.Structure M] (x y : M) : M :=
  Structure.funMap (L := Language.tn) TNFunc.mul ![x, y]

private def tnLtM {M : Type*} [Language.tn.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := Language.tn) TNRel.lt ![x, y]

variable {M : Type*} [Language.tn.Structure M]

private lemma tn_model_laws [hM : M ⊨ theoryTN] :
    (∀ x : M, ¬ tnLtM x (tnZeroM M)) ∧
    (∀ {x y z : M}, tnLtM x y → tnLtM y z → tnLtM x z) ∧
    (∀ x y : M, tnLtM x y ∨ x = y ∨ tnLtM y x) ∧
    (∀ x : M, ¬ tnLtM (tnSuccM x) x) ∧
    (∀ {x y : M}, tnLtM x y → tnLtM x (tnSuccM x) ∧ ¬ tnLtM y (tnSuccM x)) ∧
    (∀ x : M, tnAddM x (tnZeroM M) = x) ∧
    (∀ x y : M, tnAddM x (tnSuccM y) = tnSuccM (tnAddM x y)) ∧
    (∀ x : M, tnMulM x (tnZeroM M) = tnZeroM M) ∧
    (∀ x y : M, tnMulM x (tnSuccM y) = tnAddM (tnMulM x y) x) := by
  have hm := hM; rw [theoryTN_def, Theory.model_iff] at hm
  refine ⟨fun x ↦ ?_, fun {x y z} h1 h2 ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun {x y} hxy ↦ ?_,
    fun x ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h := hm tnAx1 (by simp)
    simpa [tnAx1, Sentence.Realize, Formula.Realize, tnLtM, tnZeroM, snoc1_0] using h x
  · have h := hm tnAx2 (by simp)
    simp only [tnAx2, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_tnLt, Function.comp_apply,
      Term.realize_var, Sum.elim_inr] at h
    exact h x y z ⟨h1, h2⟩
  · have h := hm tnAx3 (by simp)
    simp only [tnAx3, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_tnLt, Function.comp_apply,
      Term.realize_var, Sum.elim_inr] at h
    rcases h x y with (h1 | h2) | h3; exacts [Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr h3)]
  · have h := hm tnAx5 (by simp)
    simpa [tnAx5, Sentence.Realize, Formula.Realize, tnLtM, tnSuccM, snoc1_0] using h x
  · have h := hm tnAx6 (by simp)
    simp only [tnAx6, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      realize_tnLt, realize_tnSucc, Function.comp_apply, Term.realize_var, Sum.elim_inr] at h
    exact h x y hxy
  · have h := hm tnAx7 (by simp)
    simpa [tnAx7, Sentence.Realize, Formula.Realize, tnAddM, tnZeroM, snoc1_0] using h x
  · have h := hm tnAx8 (by simp)
    simpa [tnAx8, Sentence.Realize, Formula.Realize, tnAddM, tnSuccM, snoc1_0, snoc2_1] using h x y
  · have h := hm tnAx9 (by simp)
    simpa [tnAx9, Sentence.Realize, Formula.Realize, tnMulM, tnZeroM, snoc1_0] using h x
  · have h := hm tnAx10 (by simp)
    simpa [tnAx10, Sentence.Realize, Formula.Realize, tnMulM, tnAddM, tnSuccM,
      snoc1_0, snoc2_1] using h x y

private lemma tn_lt_irrefl [M ⊨ theoryTN] (x : M) : ¬ tnLtM x x :=
  fun h ↦ (tn_model_laws.2.2.2.2.1 h).2 (tn_model_laws.2.2.2.2.1 h).1

private lemma tn_lt_asym [M ⊨ theoryTN] {x y : M} (h1 : tnLtM x y) (h2 : tnLtM y x) : False :=
  tn_lt_irrefl x (tn_model_laws.2.1 h1 h2)

private lemma tn_le_succ [M ⊨ theoryTN] (x : M) : tnLtM x (tnSuccM x) ∨ tnSuccM x = x := by
  rcases tn_model_laws.2.2.1 (tnSuccM x) x with h | h | h
  exacts [(tn_model_laws.2.2.2.1 x h).elim, Or.inr h, Or.inl h]

private lemma evalNumeral_tnArith [M ⊨ theoryTN] (n : ℕ) :
    @evalNumeral M (tnArithStructure M) n = (tnSuccM^[n]) (tnZeroM M) := by
  let _ : Language.arithmetic.Structure M := tnArithStructure M
  have hone : Structure.funMap (L := Language.arithmetic) oneFunc ![] = tnSuccM (tnZeroM M) := rfl
  have hadd : ∀ a b : M,
      Structure.funMap (L := Language.arithmetic) addFunc ![a, b] = tnAddM a b := fun _ _ ↦ rfl
  induction n with
  | zero => rw [evalNumeral_zero]; rfl
  | succ n ih =>
    rw [evalNumeral_succ, ih, Function.iterate_succ_apply', hone, hadd,
      tn_model_laws.2.2.2.2.2.2.1, tn_model_laws.2.2.2.2.2.1]

private lemma tn_addM_evalNumeral [M ⊨ theoryTN] (m n : ℕ) :
    tnAddM (tnSuccM^[m] (tnZeroM M)) (tnSuccM^[n] (tnZeroM M)) = tnSuccM^[m + n] (tnZeroM M) := by
  induction n with
  | zero => simp [tn_model_laws.2.2.2.2.2.1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', tn_model_laws.2.2.2.2.2.2.1, ih, Nat.add_succ,
      Function.iterate_succ_apply']

private lemma tn_mulM_evalNumeral [M ⊨ theoryTN] (m n : ℕ) :
    tnMulM (tnSuccM^[m] (tnZeroM M)) (tnSuccM^[n] (tnZeroM M)) = tnSuccM^[m * n] (tnZeroM M) := by
  induction n with
  | zero => simp [tn_model_laws.2.2.2.2.2.2.2.1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', tn_model_laws.2.2.2.2.2.2.2.2, ih, tn_addM_evalNumeral,
      Nat.mul_succ]

private lemma tn_lt_evalNumeral_exists [M ⊨ theoryTN] (k : ℕ) :
    ∀ x : M, tnLtM x (tnSuccM^[k] (tnZeroM M)) → ∃ j < k, x = tnSuccM^[j] (tnZeroM M) := by
  induction k with
  | zero => intro x hx; exact (tn_model_laws.1 x hx).elim
  | succ k ih =>
    intro x hx; rw [Function.iterate_succ_apply'] at hx
    rcases tn_le_succ (tnSuccM^[k] (tnZeroM M)) with _ | heq
    · rcases tn_model_laws.2.2.1 x (tnSuccM^[k] (tnZeroM M)) with h1 | h1 | h1
      · obtain ⟨j, hj, rfl⟩ := ih x h1; exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, h1⟩
      · exact ((tn_model_laws.2.2.2.2.1 h1).2 hx).elim
    · rw [heq] at hx; obtain ⟨j, hj, rfl⟩ := ih x hx; exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

private lemma tn_numeral_add_of_succ_eq {m : ℕ}
    (hm : tnSuccM (tnSuccM^[m] (tnZeroM M)) = tnSuccM^[m] (tnZeroM M)) :
    ∀ r : ℕ, tnSuccM^[m + r] (tnZeroM M) = tnSuccM^[m] (tnZeroM M)
  | 0 => rfl
  | r + 1 => by
    rw [Nat.add_succ, Function.iterate_succ_apply', tn_numeral_add_of_succ_eq hm r, hm]

private lemma tn_numeral_strictMono_le [M ⊨ theoryTN] {m : ℕ}
    (hstrict : ∀ j < m, tnLtM (tnSuccM^[j] (tnZeroM M)) (tnSuccM^[j + 1] (tnZeroM M)))
    {a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    tnLtM (tnSuccM^[a] (tnZeroM M)) (tnSuccM^[b] (tnZeroM M)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep := hstrict b (by omega)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact tn_model_laws.2.1 (ih hlt (by omega)) hstep
    · exact hstep

private lemma tn_numeral_inj_le [M ⊨ theoryTN] {m : ℕ}
    (hstrict : ∀ j < m, tnLtM (tnSuccM^[j] (tnZeroM M)) (tnSuccM^[j + 1] (tnZeroM M)))
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (heq : tnSuccM^[a] (tnZeroM M) = tnSuccM^[b] (tnZeroM M)) : a = b := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact ((tn_lt_irrefl _) (heq ▸ tn_numeral_strictMono_le hstrict h hb)).elim
  · rfl
  · exact ((tn_lt_irrefl _) (heq.symm ▸ tn_numeral_strictMono_le hstrict h ha)).elim

private lemma tn_cutoff_eq_aux [M ⊨ theoryTN] {m : ℕ}
    (hm : tnSuccM (tnSuccM^[m] (tnZeroM M)) = tnSuccM^[m] (tnZeroM M))
    (hstrict : ∀ j < m, tnLtM (tnSuccM^[j] (tnZeroM M)) (tnSuccM^[j + 1] (tnZeroM M)))
    {val res : ℕ} (hres : res < m) :
    tnSuccM^[val] (tnZeroM M) = tnSuccM^[res] (tnZeroM M) ↔ val = res := by
  by_cases hv : val ≤ m
  · exact ⟨tn_numeral_inj_le hstrict hv hres.le, congrArg (fun k ↦ tnSuccM^[k] (tnZeroM M))⟩
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hv)
    rw [hr, tn_numeral_add_of_succ_eq hm]
    exact ⟨fun h ↦ by have := tn_numeral_inj_le hstrict le_rfl hres.le h; omega, fun h ↦ by omega⟩

private lemma snoc_numeral_eq {k : ℕ} (zs : Fin k → ℕ) (u : ℕ) :
    @Fin.snoc _ (fun _ ↦ M) (fun i ↦ tnSuccM^[zs i] (tnZeroM M)) (tnSuccM^[u] (tnZeroM M)) =
      fun i ↦ tnSuccM^[(@Fin.snoc _ (fun _ ↦ ℕ) zs u i)] (tnZeroM M) := by
  ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma tn_isPureDelta0_cutoff_iff [M ⊨ theoryTN] {m : ℕ}
    (hm : tnSuccM (tnSuccM^[m] (tnZeroM M)) = tnSuccM^[m] (tnZeroM M))
    (hstrict : ∀ j < m, tnLtM (tnSuccM^[j] (tnZeroM M)) (tnSuccM^[j + 1] (tnZeroM M))) :
    ∀ {k : ℕ} {φ : Language.tn.BoundedFormula Empty k} (_hφ : φ.IsPureDelta0)
      (zs : Fin k → ℕ) (_hzs : ∀ i, zs i < m),
      @BoundedFormula.Realize Language.tn M _ Empty k φ Empty.elim
        (fun i ↦ tnSuccM^[zs i] (tnZeroM M)) ↔
        @BoundedFormula.Realize Language.tn ℕ instTNStructureNat Empty k φ Empty.elim zs
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .varEq (.inl e) _, _, _ => e.elim
  | _, _, .varEq (.inr _) (.inl e), _, _ => e.elim
  | _, _, .varEq (.inr i) (.inr j), zs, hzs => by
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
    exact tn_cutoff_eq_aux hm hstrict (hzs j)
  | _, _, .varLt (.inl e) _, _, _ => e.elim
  | _, _, .varLt (.inr _) (.inl e), _, _ => e.elim
  | _, _, .varLt (.inr i) (.inr j), zs, hzs => by
    simp only [realize_tnLt, Term.realize_var, Sum.elim_inr, relMap_tn_nat_lt]
    change tnLtM (tnSuccM^[zs i] (tnZeroM M)) (tnSuccM^[zs j] (tnZeroM M)) ↔ zs i < zs j
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ tn_numeral_strictMono_le hstrict hlt (hzs j).le⟩
    rcases lt_trichotomy (zs i) (zs j) with h | h | h
    · exact h
    · rw [h] at hlt; exact (tn_lt_irrefl _ hlt).elim
    · exact (tn_lt_asym hlt (tn_numeral_strictMono_le hstrict h (hzs i).le)).elim
  | _, _, .succEq (.inl e) _, _, _ => e.elim
  | _, _, .succEq (.inr _) (.inl e), _, _ => e.elim
  | _, _, .succEq (.inr i) (.inr j), zs, hzs => by
    simp only [BoundedFormula.realize_bdEqual, realize_tnSucc, Term.realize_var, Sum.elim_inr,
      funMap_tn_nat_succ, Matrix.cons_val_zero]
    change tnSuccM (tnSuccM^[zs i] (tnZeroM M)) = tnSuccM^[zs j] (tnZeroM M) ↔ zs i + 1 = zs j
    rw [← Function.iterate_succ_apply' tnSuccM (zs i) (tnZeroM M)]
    exact tn_cutoff_eq_aux hm hstrict (hzs j)
  | _, _, .addEq (.inl e) _ _, _, _ => e.elim
  | _, _, .addEq (.inr _) (.inl e) _, _, _ => e.elim
  | _, _, .addEq (.inr _) (.inr _) (.inl e), _, _ => e.elim
  | _, _, .addEq (.inr i) (.inr j) (.inr l), zs, hzs => by
    simp only [BoundedFormula.realize_bdEqual, realize_tnAdd, Term.realize_var, Sum.elim_inr,
      funMap_tn_nat_add, Matrix.cons_val_zero, Matrix.cons_val_one]
    change tnAddM (tnSuccM^[zs i] (tnZeroM M)) (tnSuccM^[zs j] (tnZeroM M)) =
      tnSuccM^[zs l] (tnZeroM M) ↔ zs i + zs j = zs l
    rw [tn_addM_evalNumeral]; exact tn_cutoff_eq_aux hm hstrict (hzs l)
  | _, _, .mulEq (.inl e) _ _, _, _ => e.elim
  | _, _, .mulEq (.inr _) (.inl e) _, _, _ => e.elim
  | _, _, .mulEq (.inr _) (.inr _) (.inl e), _, _ => e.elim
  | _, _, .mulEq (.inr i) (.inr j) (.inr l), zs, hzs => by
    simp only [BoundedFormula.realize_bdEqual, realize_tnMul, Term.realize_var, Sum.elim_inr,
      funMap_tn_nat_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    change tnMulM (tnSuccM^[zs i] (tnZeroM M)) (tnSuccM^[zs j] (tnZeroM M)) =
      tnSuccM^[zs l] (tnZeroM M) ↔ zs i * zs j = zs l
    rw [tn_mulM_evalNumeral]; exact tn_cutoff_eq_aux hm hstrict (hzs l)
  | _, _, .imp h₁ h₂, zs, hzs => by
    simp only [BoundedFormula.realize_imp, tn_isPureDelta0_cutoff_iff hm hstrict h₁ zs hzs,
      tn_isPureDelta0_cutoff_iff hm hstrict h₂ zs hzs]
  | _, _, .bdAllLt (.inl e) _, _, _ => e.elim
  | _, _, .bdAllLt (.inr b) hψ, zs, hzs => by
    simp only [realize_tnBdAllLt, Term.realize_var, Sum.elim_inr, relMap_tn_nat_lt,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hbd : ∀ u < zs b, ∀ i, @Fin.snoc _ (fun _ ↦ ℕ) zs u i < m := fun u hu ↦
      Fin.lastCases (by simpa using lt_trans hu (hzs b)) (fun j ↦ by simpa using hzs j)
    refine ⟨fun h u hu ↦ ?_, fun h x hx ↦ ?_⟩
    · have h' := h (tnSuccM^[u] (tnZeroM M)) (tn_numeral_strictMono_le hstrict hu (hzs b).le)
      rw [snoc_numeral_eq] at h'
      exact (tn_isPureDelta0_cutoff_iff hm hstrict hψ (Fin.snoc zs u) (hbd u hu)).mp h'
    · obtain ⟨u, hu, rfl⟩ := tn_lt_evalNumeral_exists (zs b) x hx
      rw [snoc_numeral_eq]
      exact (tn_isPureDelta0_cutoff_iff hm hstrict hψ (Fin.snoc zs u) (hbd u hu)).mpr (h u hu)
  | _, _, .bdExLt (.inl e) _, _, _ => e.elim
  | _, _, .bdExLt (.inr b) hψ, zs, hzs => by
    simp only [realize_tnBdExLt, Term.realize_var, Sum.elim_inr, relMap_tn_nat_lt,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hbd : ∀ u < zs b, ∀ i, @Fin.snoc _ (fun _ ↦ ℕ) zs u i < m := fun u hu ↦
      Fin.lastCases (by simpa using lt_trans hu (hzs b)) (fun j ↦ by simpa using hzs j)
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hψx⟩; obtain ⟨u, hu, rfl⟩ := tn_lt_evalNumeral_exists (zs b) x hx
      rw [snoc_numeral_eq] at hψx
      exact ⟨u, hu, (tn_isPureDelta0_cutoff_iff hm hstrict hψ (Fin.snoc zs u) (hbd u hu)).mp hψx⟩
    · rintro ⟨u, hu, hψu⟩
      refine ⟨tnSuccM^[u] (tnZeroM M), tn_numeral_strictMono_le hstrict hu (hzs b).le, ?_⟩
      rw [snoc_numeral_eq]
      exact (tn_isPureDelta0_cutoff_iff hm hstrict hψ (Fin.snoc zs u) (hbd u hu)).mpr hψu

end TNTheoryProperties

/-- Purity transfer lemma: a pure $\Delta_0$-formula evaluated at arguments `< m` has the exact
same truth value in `Fin (m + 1)` as in `ℕ`. -/
theorem realize_isPureDelta0_finSucc_iff (m : ℕ) {k : ℕ}
    {φ : Language.tn.BoundedFormula Empty k} (hφ : φ.IsPureDelta0)
    (zs : Fin k → ℕ) (hzs : ∀ i, zs i < m) :
    @BoundedFormula.Realize Language.tn (Fin (m + 1)) (instTNStructureFinSucc m) Empty k φ
      Empty.elim (fun i ↦ ⟨zs i, Nat.lt_succ_of_lt (hzs i)⟩) ↔
      @BoundedFormula.Realize Language.tn ℕ instTNStructureNat Empty k φ Empty.elim zs := by
  have hnum : ∀ r : ℕ, (tnSuccM^[r] (tnZeroM (Fin (m + 1)))) =
      ⟨min m r, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := fun r ↦ by
    induction r with
    | zero => apply Fin.ext; simp [tnZeroM]
    | succ r ih => rw [Function.iterate_succ_apply', ih]; apply Fin.ext; simp [tnSuccM]; omega
  have hm : tnSuccM (tnSuccM^[m] (tnZeroM (Fin (m + 1)))) =
      tnSuccM^[m] (tnZeroM (Fin (m + 1))) := by
    rw [← Function.iterate_succ_apply' tnSuccM m (tnZeroM (Fin (m + 1))), hnum, hnum]
    apply Fin.ext; simp
  have hstrict : ∀ j < m, tnLtM (tnSuccM^[j] (tnZeroM (Fin (m + 1))))
      (tnSuccM^[j + 1] (tnZeroM (Fin (m + 1)))) := fun j hj ↦ by
    rw [hnum, hnum]
    simp only [tnLtM, relMap_tn_finSucc_lt, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  have heq : (fun i : Fin k ↦ (⟨zs i, Nat.lt_succ_of_lt (hzs i)⟩ : Fin (m + 1))) =
      fun i ↦ tnSuccM^[zs i] (tnZeroM (Fin (m + 1))) := by
    ext i; rw [hnum]; exact (min_eq_right (hzs i).le).symm
  rw [heq]; exact tn_isPureDelta0_cutoff_iff hm hstrict hφ zs hzs

/-- **Finite-model lemma for true pure $\Sigma_1$-sentences**: if `ℕ ⊨ σ.toSentence`, then
`σ.bracketTheory` has a finite model `Fin (m + 1)`. -/
theorem exists_finSucc_models_bracketTheory_of_nat_models (σ : PureSigma1Sentence)
    (hσ : ℕ ⊨ σ.toSentence) : ∃ m : ℕ, Fin (m + 1) ⊨ σ.bracketTheory := by
  obtain ⟨ys, hys⟩ := (PureSigma1Sentence.realize_toSentence_iff σ).mp hσ
  let m : ℕ := Finset.univ.sup ys + 1
  have hym : ∀ i : Fin σ.arity, ys i < m := fun i ↦
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  refine ⟨m, ?_⟩
  rw [PureSigma1Sentence.bracketTheory_def, Theory.model_insert_iff]
  refine ⟨?_, finSucc_models_theoryTN m⟩
  rw [PureSigma1Sentence.realize_bracketAxiom_iff]
  exact ⟨⟨m, Nat.lt_succ_self m⟩, fun i ↦ ⟨ys i, Nat.lt_succ_of_lt (hym i)⟩, hym,
    (realize_isPureDelta0_finSucc_iff m σ.isPure ys hym).mpr hys⟩

/-- In `ℕ`, `σ.bracketTheory` holds if and only if `σ.toSentence` holds. -/
theorem PureSigma1Sentence.nat_models_bracketTheory_iff (σ : PureSigma1Sentence) :
    (ℕ ⊨ σ.bracketTheory) ↔ (ℕ ⊨ σ.toSentence) := by
  rw [PureSigma1Sentence.bracketTheory_def, Theory.model_insert_iff]
  refine ⟨fun ⟨hax, _⟩ ↦ ?_, fun hσ ↦ ⟨?_, nat_models_theoryTN⟩⟩
  · obtain ⟨_, ys, _, hys⟩ := (PureSigma1Sentence.realize_bracketAxiom_iff σ).mp hax
    exact (PureSigma1Sentence.realize_toSentence_iff σ).mpr ⟨ys, hys⟩
  · obtain ⟨ys, hys⟩ := (PureSigma1Sentence.realize_toSentence_iff σ).mp hσ
    rw [PureSigma1Sentence.realize_bracketAxiom_iff]
    exact ⟨Finset.univ.sup ys + 1, ys,
      fun i ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)), hys⟩

private lemma listSup_evalNumeral_iff' {M : Type*} [Language.arithmetic.Structure M]
    (xs : Fin 1 → M) (n : ℕ) :
    (BoundedFormula.listSup (List.ofFn fun i : Fin (n + 1) ↦
      (&0 : Language.arithmetic.Term (Empty ⊕ Fin 1)) ='
        ((i : ℕ) : Language.arithmetic.Term _))).Realize Empty.elim xs ↔
      ∃ k ≤ n, xs 0 = evalNumeral M k := by
  simp only [BoundedFormula.realize_listSup, List.mem_ofFn]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    simp only [BoundedFormula.realize_bdEqual, realize_natCast_eq_evalNumeral] at hi
    exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, hi⟩
  · rintro ⟨k, hk, hxk⟩; exact ⟨_, ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩, by simp [hxk]⟩

private lemma realize_tnArith_le {M : Type*} [Language.tn.Structure M]
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin 1)) (xs : Fin 1 → M) :
    @BoundedFormula.Realize Language.arithmetic M (tnArithStructure M) Empty 1
        (Term.le t₁ t₂) Empty.elim xs ↔
      tnLtM (@Term.realize Language.arithmetic M (tnArithStructure M) _ (Sum.elim Empty.elim xs) t₁)
        (@Term.realize Language.arithmetic M (tnArithStructure M) _ (Sum.elim Empty.elim xs) t₂) ∨
      @Term.realize Language.arithmetic M (tnArithStructure M) _ (Sum.elim Empty.elim xs) t₁ =
        @Term.realize Language.arithmetic M (tnArithStructure M) _ (Sum.elim Empty.elim xs) t₂ := by
  let _ : Language.arithmetic.Structure M := tnArithStructure M
  simp only [Term.le, Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize]
  change (Structure.RelMap (L := Language.tn) TNRel.lt _ ∨ _) ↔ _
  exact iff_of_eq (congrArg₂ Or (congrArg (Structure.RelMap (L := Language.tn) TNRel.lt)
    (funext fun i ↦ by fin_cases i <;> rfl)) rfl)

/-- If a pure $\Sigma_1$-sentence `σ` is false in `ℕ`, then every model `M ⊨ σ.bracketTheory`
satisfies `theoryR` under `tnArithStructure M`. -/
theorem tnArithStructure_models_theoryR_of_models_bracketTheory (σ : PureSigma1Sentence)
    (hσ : ¬ (ℕ ⊨ σ.toSentence)) (M : Type*) [Language.tn.Structure M] [M ⊨ σ.bracketTheory] :
    @Theory.Model Language.arithmetic M (tnArithStructure M) theoryR := by
  have hTN : M ⊨ theoryTN :=
    Theory.Model.mono (inferInstance : M ⊨ σ.bracketTheory) (Set.subset_insert _ _)
  have hAx : M ⊨ σ.bracketAxiom :=
    Theory.realize_sentence_of_mem σ.bracketTheory (Set.mem_insert _ _)
  have hno_fix : ∀ n : ℕ, tnSuccM (tnSuccM^[n] (tnZeroM M)) ≠ tnSuccM^[n] (tnZeroM M) := by
    classical
    intro n h_ex_eq
    have hex : ∃ k : ℕ, tnSuccM (tnSuccM^[k] (tnZeroM M)) = tnSuccM^[k] (tnZeroM M) := ⟨n, h_ex_eq⟩
    let m : ℕ := Nat.find hex
    have hm : tnSuccM (tnSuccM^[m] (tnZeroM M)) = tnSuccM^[m] (tnZeroM M) := Nat.find_spec hex
    have hstrict : ∀ j < m, tnLtM (tnSuccM^[j] (tnZeroM M)) (tnSuccM^[j + 1] (tnZeroM M)) :=
      fun j hj ↦ by
        rw [Function.iterate_succ_apply']; exact (tn_le_succ _).resolve_right (Nat.find_min hex hj)
    have hle_m : ∀ c : M, tnLtM c (tnSuccM^[m] (tnZeroM M)) ∨ c = tnSuccM^[m] (tnZeroM M) := fun c ↦
      match tn_model_laws.2.2.1 c (tnSuccM^[m] (tnZeroM M)) with
      | .inl h => .inl h | .inr (.inl h) => .inr h
      | .inr (.inr h) => (tn_lt_irrefl _ (hm ▸ (tn_model_laws.2.2.2.2.1 h).1)).elim
    obtain ⟨c, ys, hlt, hys⟩ := (PureSigma1Sentence.realize_bracketAxiom_iff σ).mp hAx
    have hlt_m : ∀ i : Fin σ.arity, tnLtM (ys i) (tnSuccM^[m] (tnZeroM M)) := fun i ↦
      (hle_m c).elim (fun hc ↦ tn_model_laws.2.1 (hlt i) hc) (fun hc ↦ hc ▸ hlt i)
    choose u hu_lt hu_eq using fun i ↦ tn_lt_evalNumeral_exists m (ys i) (hlt_m i)
    have hys' : @BoundedFormula.Realize Language.tn M _ Empty σ.arity σ.body Empty.elim
        (fun i ↦ tnSuccM^[u i] (tnZeroM M)) := by
      rwa [show (fun i ↦ tnSuccM^[u i] (tnZeroM M)) = ys from funext fun i ↦ (hu_eq i).symm]
    exact hσ ((PureSigma1Sentence.realize_toSentence_iff σ).mpr
      ⟨u, (tn_isPureDelta0_cutoff_iff hm hstrict σ.isPure u hu_lt).mp hys'⟩)
  have hstrict_all : ∀ n : ℕ, tnLtM (tnSuccM^[n] (tnZeroM M)) (tnSuccM^[n + 1] (tnZeroM M)) :=
    fun n ↦ by rw [Function.iterate_succ_apply']; exact (tn_le_succ _).resolve_right (hno_fix n)
  let _ : Language.arithmetic.Structure M := tnArithStructure M
  have hpair : ∀ a b : ℕ, (fun i : Fin 2 ↦ @Term.realize Language.arithmetic M (tnArithStructure M)
      _ (Sum.elim default default) (![(a : Language.arithmetic.Term (Empty ⊕ Fin 0)), b] i)) =
      ![evalNumeral M a, evalNumeral M b] := fun a b ↦ by
    ext i; fin_cases i <;> simp [realize_natCast_eq_evalNumeral]
  rw [theoryR_def, Theory.model_iff]
  rintro τ (rfl | ((((⟨m, n, rfl⟩ | ⟨m, n, rfl⟩) | ⟨m, n, hmn, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩))
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      Arithmetic.one_def, Constants.term, Term.realize_func, realize_natCast_eq_evalNumeral,
      evalNumeral_tnArith]
    rfl
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      Arithmetic.add_def, Functions.apply₂, Term.realize_func, hpair,
      realize_natCast_eq_evalNumeral, evalNumeral_tnArith]
    exact tn_addM_evalNumeral m n
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      Arithmetic.mul_def, Functions.apply₂, Term.realize_func, hpair,
      realize_natCast_eq_evalNumeral, evalNumeral_tnArith]
    exact tn_mulM_evalNumeral m n
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_natCast_eq_evalNumeral, evalNumeral_tnArith]
    intro heq; rcases lt_or_gt_of_ne hmn with h | h
    · exact tn_lt_irrefl _ (heq ▸
        tn_numeral_strictMono_le (m := max m n) (fun j _ ↦ hstrict_all j) h (le_max_right _ _))
    · exact tn_lt_irrefl _ (heq.symm ▸
        tn_numeral_strictMono_le (m := max m n) (fun j _ ↦ hstrict_all j) h (le_max_left _ _))
  · simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
      BoundedFormula.realize_iff]
    intro x; rw [realize_tnArith_le, listSup_evalNumeral_iff']
    simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, realize_natCast_eq_evalNumeral,
      evalNumeral_tnArith, snoc1_0]
    refine ⟨fun h ↦ h.elim (fun hlt ↦ match tn_lt_evalNumeral_exists n x hlt with
        | ⟨k, hk, heq⟩ => ⟨k, hk.le, heq ▸ rfl⟩) (fun heq ↦ ⟨n, le_rfl, heq ▸ rfl⟩), ?_⟩
    rintro ⟨k, hk, rfl⟩
    exact (lt_or_eq_of_le hk).imp
      (fun hlt ↦ tn_numeral_strictMono_le (m := n) (fun j _ ↦ hstrict_all j) hlt le_rfl)
      (congrArg (fun j ↦ tnSuccM^[j] (tnZeroM M)))
  · simp only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
      BoundedFormula.realize_sup]
    intro x; rw [realize_tnArith_le, realize_tnArith_le]
    simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, realize_natCast_eq_evalNumeral,
      evalNumeral_tnArith, snoc1_0]
    rcases tn_model_laws.2.2.1 x (tnSuccM^[n] (tnZeroM M)) with h | rfl | h
    exacts [.inl (.inl h), .inl (.inr rfl), .inr (.inl h)]

/-- If a pure $\Sigma_1$-sentence `σ` is false in `ℕ`, then `σ.bracketTheory` interprets
`theoryR` via `tnToArithInterp`. -/
theorem PureSigma1Sentence.bracketTheory_interpretsVia_theoryR_of_not_nat_models
    (σ : PureSigma1Sentence) (hσ : ¬ (ℕ ⊨ σ.toSentence)) :
    σ.bracketTheory.InterpretsVia theoryR tnToArithInterp := by
  refine ⟨fun τ hτ ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
    fun τ hτ ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  · have hmod := M.is_model; let _ : Language.arithmetic.Structure M := tnArithStructure M
    exact ((SyntacticInterpretation.models_validityTheory_iff _ M).mpr
      (tnToArithInterp_interprets M).validIn).realize_of_mem τ hτ
  · have hmod : M ⊨ σ.bracketTheory := M.is_model
    let _ : Language.arithmetic.Structure M := tnArithStructure M
    have hR := tnArithStructure_models_theoryR_of_models_bracketTheory σ hσ M
    exact (tnToArithInterp.realize_translateSentence_iff
      (tnToArithInterp_interprets M) τ).mpr
      (@Theory.realize_sentence_of_mem Language.arithmetic M (tnArithStructure M) theoryR hR τ hτ)

end Arithmetic

/-! ### 6. Essential Undecidability, Finite Models, Visser's Principle, and Non-Minimality -/

namespace Language.Theory

open FirstOrder.Arithmetic

/-- **Tarski's Undecidability Theorem**: every satisfiable theory over a computable language
interpreting `FirstOrder.Arithmetic.theoryR` is undecidable. -/
theorem isUndecidable_of_isSatisfiable_of_interprets_theoryR
    {L : Language.{0, 0}} [ComputableLanguage L] {T : L.Theory}
    (hsat : T.IsSatisfiable) (hI : T.Interprets FirstOrder.Arithmetic.theoryR) :
    T.IsUndecidable := by
  obtain ⟨I, hI⟩ := hI; obtain ⟨M⟩ := hsat
  intro hdec
  have hcomp : ComputablePred fun n ↦ ¬ T.consequenceCodes (diagCode I n) := by
    classical exact (Computable.computablePred (hdec.decide.comp (computable_diagCode I))).not
  obtain ⟨φ, hφ⟩ := FirstOrder.Arithmetic.exists_strong_rep_of_computablePred.{0} hcomp
  let θ : L.BoundedFormula Empty 1 := I.translateFormula false φ
  let ψ : L.Sentence := I.atNumeral θ (encodeBoundedFormula θ)
  have hiff : ∀ (M' : Type) [Nonempty M'] [L.Structure M'] [M' ⊨ T],
      (M' ⊨ ψ) ↔ ¬ (T ⊨ᵇ ψ) := fun M' _ _ _ ↦ by
    let hV := hI.validIn_of_models M'
    let N := I.InterpretedQuotient M' hV.equivalence
    let _ : Language.arithmetic.Structure N := hV.quotientStructure
    have _ : N ⊨ FirstOrder.Arithmetic.theoryR := hI.models_quotient M'
    rw [SyntacticInterpretation.realize_atNumeral_translateFormula_iff I hV.interprets_quotient,
      hφ N (encodeBoundedFormula θ), diagCode_encodeBoundedFormula,
      consequenceCodes_encodeSentence_iff]
  by_cases hT : T ⊨ᵇ ψ
  · exact (hiff M).mp (hT.realize_sentence M) hT
  · exact hT (models_sentence_iff.mpr fun M' ↦ (hiff M').mpr hT)

/-- Every satisfiable theory over a computable language interpreting `theoryR` is essentially
undecidable. -/
theorem isEssentiallyUndecidable_of_interprets_theoryR
    {L : Language.{0, 0}} [ComputableLanguage L] {T : L.Theory}
    (hsat : T.IsSatisfiable) (hI : T.Interprets FirstOrder.Arithmetic.theoryR) :
    T.IsEssentiallyUndecidable :=
  ⟨hsat, fun _ hsub hsat' ↦
    isUndecidable_of_isSatisfiable_of_interprets_theoryR hsat' (hI.mono_left hsub)⟩

/-- Every unsatisfiable theory trivially interprets every theory `S` via a constant `⊤`
interpretation. -/
theorem interprets_of_not_isSatisfiable {L L' : Language.{0, 0}}
    {T : L.Theory} (hT : ¬ T.IsSatisfiable) (S : L'.Theory) : T.Interprets S :=
  ⟨⟨⊤, ⊤, fun _ ↦ ⊤, fun _ ↦ ⊤⟩,
    fun _ _ ↦ models_sentence_iff.mpr fun M ↦ (hT ⟨M⟩).elim,
    fun _ _ ↦ models_sentence_iff.mpr fun M ↦ (hT ⟨M⟩).elim⟩

end Language.Theory

namespace Arithmetic

/-- Tarski–Mostowski–Robinson's `theoryR` ($\mathsf{R}$) is essentially undecidable. -/
theorem theoryR_isEssentiallyUndecidable : theoryR.IsEssentiallyUndecidable :=
  Language.Theory.isEssentiallyUndecidable_of_interprets_theoryR
    (Language.Theory.Model.isSatisfiable ℕ) (Language.Theory.Interprets.refl theoryR)

end Arithmetic

end FirstOrder
