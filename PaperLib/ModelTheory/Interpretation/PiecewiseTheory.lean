module

public import PaperLib.ModelTheory.Interpretation.PiecewiseInterpretation

import Mathlib.Data.Finset.Card
import TauCeti.ModelTheory.Semantics

/-!
# Composition and Transitivity for Piecewise Multi-Dimensional Interpretations

This module constructs general parameterized composition `PiecewiseInterpretation.comp` of
piecewise multi-dimensional first-order interpretations across arbitrary signatures, handling both
one-element models (trivial parameter padding) and nontrivial models (distinct-tag encoding of
piece choices and coordinate tuples), and establishes `Theory.PiecewiseInterpretsVia.comp` and
transitivity `Theory.PiecewiseInterprets.trans`.

## Main declarations

- `FirstOrder.Language.PiecewiseInterpretation.compPiecesList`,
  `FirstOrder.Language.PiecewiseInterpretation.compPieceAt`,
  `FirstOrder.Language.PiecewiseInterpretation.compDim`,
  `FirstOrder.Language.PiecewiseInterpretation.compParamDim`: piece enumeration and dimension data
  for composite piecewise interpretations.
- `FirstOrder.Language.PiecewiseInterpretation.comp`: syntactic composition of piecewise
  multi-dimensional interpretations with parameters.
- `FirstOrder.Language.Theory.PiecewiseInterpretsVia.comp`: semantic preservation of theory
  interpretation under composition.
- `FirstOrder.Language.Theory.PiecewiseInterprets.trans`: transitivity of piecewise
  interpretability across first-order theories.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder BoundedFormula

/-! ### 1. Composition and Transitivity of Piecewise Interpretations -/

section PiecewiseComposition

universe u₁ v₁ u₂ v₂ u₃ v₃ w

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}

namespace PiecewiseInterpretation

/-- List of all composite piece tags `⟨q, ps⟩` where `q : Fin J.numPieces` and
`ps : Fin (J.dim q) → Fin I.numPieces`. -/
def compPiecesList (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) :
    List (Σ q : Fin J.numPieces, Fin (J.dim q) → Fin I.numPieces) :=
  (List.finRange J.numPieces).flatMap fun q ↦
    (allPieceTuples I.numPieces (J.dim q)).map fun ps ↦ ⟨q, ps⟩

/-- Every composite piece tag `⟨q, ps⟩` belongs to `compPiecesList I J`. -/
lemma mem_compPiecesList (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    (q : Fin J.numPieces) (ps : Fin (J.dim q) → Fin I.numPieces) :
    ⟨q, ps⟩ ∈ compPiecesList I J :=
  List.mem_flatMap.mpr ⟨q, List.mem_finRange q,
    List.mem_map.mpr ⟨ps, mem_allPieceTuples ps, rfl⟩⟩

/-- The `r`-th composite piece tag `⟨q, ps⟩` in `compPiecesList I J`. -/
def compPieceAt (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) (r : Fin (compPiecesList I J).length) :
    Σ q : Fin J.numPieces, Fin (J.dim q) → Fin I.numPieces :=
  (compPiecesList I J)[r]

private lemma exists_compPieceAt (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃)
    (q : Fin J.numPieces) (ps : Fin (J.dim q) → Fin I.numPieces) :
    ∃ r : Fin (compPiecesList I J).length, compPieceAt I J r = ⟨q, ps⟩ := by
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp (mem_compPiecesList I J q ps)
  exact ⟨⟨r, hr⟩, hget⟩

/-- Dimension of composite piece `r`. -/
def compDim (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    (r : Fin (compPiecesList I J).length) : ℕ :=
  sumFin fun j : Fin (J.dim (compPieceAt I J r).1) ↦ I.dim ((compPieceAt I J r).2 j)

/-- Parameter dimension of `I.comp J`. -/
def compParamDim (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) : ℕ :=
  I.paramDim + 2 + J.paramDim * I.numPieces + J.paramDim * sumFin I.dim

private def compParamEquiv (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) :
    Fin I.paramDim ⊕ Fin 2 ⊕ (Fin J.paramDim × Fin I.numPieces) ⊕
      (Fin J.paramDim × Σ p : Fin I.numPieces, Fin (I.dim p)) ≃
    Fin (compParamDim I J) :=
  let eTag : (Fin J.paramDim × Fin I.numPieces) ≃ Fin (J.paramDim * I.numPieces) :=
    finProdFinEquiv
  let eCoord : (Fin J.paramDim × Σ p : Fin I.numPieces, Fin (I.dim p)) ≃
      Fin (J.paramDim * sumFin I.dim) :=
    (_root_.Equiv.prodCongr (_root_.Equiv.refl _) (sigmaDimEquiv I.dim)).trans finProdFinEquiv
  let e34 := (_root_.Equiv.sumCongr eTag eCoord).trans finSumFinEquiv
  let e234 := (_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin 2)) e34).trans finSumFinEquiv
  let eAll := (_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin I.paramDim)) e234).trans
    finSumFinEquiv
  eAll.trans (Fin.castOrderIso (by simp [compParamDim]; omega)).toEquiv

private def compParamW (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    (k : Fin I.paramDim) : Fin (compParamDim I J) :=
  compParamEquiv I J (Sum.inl k)

private def compParamC0 (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) : Fin (compParamDim I J) :=
  compParamEquiv I J (Sum.inr (Sum.inl 0))

private def compParamC1 (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) : Fin (compParamDim I J) :=
  compParamEquiv I J (Sum.inr (Sum.inl 1))

private def compParamTag (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    (k : Fin J.paramDim) (p : Fin I.numPieces) : Fin (compParamDim I J) :=
  compParamEquiv I J (Sum.inr (Sum.inr (Sum.inl (k, p))))

private def compParamCoord (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) (k : Fin J.paramDim) (p : Fin I.numPieces)
    (j : Fin (I.dim p)) : Fin (compParamDim I J) :=
  compParamEquiv I J (Sum.inr (Sum.inr (Sum.inr (k, ⟨p, j⟩))))

private def allEqFormula {L : Language.{u₁, v₁}} {γ : Type*} : L.BoundedFormula γ 0 :=
  relabelFree Empty.elim (∀' ∀' (Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)))

private lemma realize_allEqFormula_iff {M : Type w} [L₁.Structure M] {γ : Type*} (v : γ → M) :
    (allEqFormula (L := L₁)).Realize v default ↔ Subsingleton M := by
  rw [allEqFormula, realize_relabelFree, realize_all]
  simp only [realize_all, realize_bdEqual, Term.realize_var, Sum.elim_inr, Fin.snoc,
    Fin.val_zero, Fin.val_one, Nat.zero_lt_succ, ↓reduceDIte, lt_irrefl, subsingleton_iff]
  rfl

private def firstFormula {γ : Type*} {n : ℕ} (cond : Fin n → L₁.BoundedFormula γ 0)
    (i : Fin n) : L₁.BoundedFormula γ 0 :=
  cond i ⊓
    listInf ((List.finRange i.val).map fun j ↦ ∼(cond ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))

private lemma realize_firstFormula_iff {M : Type w} [L₁.Structure M] {γ : Type*} {n : ℕ}
    {cond : Fin n → L₁.BoundedFormula γ 0} {i : Fin n} {v : γ → M} :
    (firstFormula cond i).Realize v default ↔
      (cond i).Realize v default ∧
        ∀ j : Fin n, j.val < i.val → ¬(cond j).Realize v default := by
  simp only [firstFormula, realize_inf, realize_listInf, List.mem_map, List.mem_finRange,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, realize_not]
  exact and_congr Iff.rfl ⟨fun h j hj ↦ h ⟨j.val, hj⟩ trivial,
    fun h j _ ↦ h ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ j.isLt⟩

private lemma realize_firstFormula_unique {M : Type w} [L₁.Structure M] {γ : Type*} {n : ℕ}
    {cond : Fin n → L₁.BoundedFormula γ 0} {i₁ i₂ : Fin n} {v : γ → M}
    (h₁ : (firstFormula cond i₁).Realize v default)
    (h₂ : (firstFormula cond i₂).Realize v default) : i₁ = i₂ := by
  rw [realize_firstFormula_iff] at h₁ h₂
  rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · exact False.elim (h₂.2 i₁ hlt h₁.1)
  · exact Fin.ext heq
  · exact False.elim (h₁.2 i₂ hgt h₂.1)

private lemma exists_realize_firstFormula {M : Type w} [L₁.Structure M] {γ : Type*} {n : ℕ}
    {cond : Fin n → L₁.BoundedFormula γ 0} {v : γ → M}
    (hex : ∃ i : Fin n, (cond i).Realize v default) :
    ∃ i : Fin n, (firstFormula cond i).Realize v default := by
  classical
  have hexN : ∃ m : ℕ, ∃ hm : m < n, (cond ⟨m, hm⟩).Realize v default :=
    let ⟨i, hi⟩ := hex; ⟨i.val, i.isLt, hi⟩
  let m₀ := Nat.find hexN
  obtain ⟨hm₀, hcond₀⟩ := Nat.find_spec hexN
  refine ⟨⟨m₀, hm₀⟩, (realize_firstFormula_iff).mpr ⟨hcond₀, fun j hj hcj ↦ ?_⟩⟩
  exact Nat.find_min hexN hj ⟨Nat.lt_trans hj hm₀, hcj⟩

private def liftJFormula (I : L₁.PiecewiseInterpretation L₂) {β α γ : Type*}
    (pwJ : β → Fin I.numPieces) (pα : α → Fin I.numPieces) (pwI : Fin I.paramDim → γ)
    (uParam : ∀ k : β, Fin (I.dim (pwJ k)) → γ) (uArg : ∀ a : α, Fin (I.dim (pα a)) → γ)
    (ψ : L₂.BoundedFormula (β ⊕ α) 0) : L₁.BoundedFormula γ 0 :=
  relabelFree
    (Sum.elim pwI (Sum.elim
      (fun ⟨x, j⟩ ↦ match x with | .inl k => uParam k j | .inr a => uArg a j)
      (fun (i : Σ i : Fin 0, Fin (I.dim (Fin.elim0 i))) ↦ Fin.elim0 i.1)))
    (I.translateFormulaWith (Sum.elim pwJ pα) Fin.elim0 ψ)

private lemma realize_liftJFormula_iff {M : Type w} {Q : Type*} [L₁.Structure M] [L₂.Structure Q]
    (I : L₁.PiecewiseInterpretation L₂) {wI : Fin I.paramDim → M} {πI : I.PieceTuple M → Q}
    (hI : I.InterpretsAt M Q wI πI) {β α γ : Type*}
    (pwJ : β → Fin I.numPieces) (pα : α → Fin I.numPieces) (pwI : Fin I.paramDim → γ)
    (uParam : ∀ k : β, Fin (I.dim (pwJ k)) → γ) (uArg : ∀ a : α, Fin (I.dim (pα a)) → γ)
    (ψ : L₂.BoundedFormula (β ⊕ α) 0) (v : γ → M) (hvw : v ∘ pwI = wI)
    (hup : ∀ k, (⟨pwJ k, fun j ↦ v (uParam k j)⟩ : I.PieceTuple M) ∈ I.domSet M wI)
    (hua : ∀ a, (⟨pα a, fun j ↦ v (uArg a j)⟩ : I.PieceTuple M) ∈ I.domSet M wI) :
    (liftJFormula I pwJ pα pwI uParam uArg ψ).Realize v default ↔
      ψ.Realize (Sum.elim (fun k ↦ πI ⟨pwJ k, fun j ↦ v (uParam k j)⟩)
        (fun a ↦ πI ⟨pα a, fun j ↦ v (uArg a j)⟩)) default := by
  rw [liftJFormula, realize_relabelFree]
  have hu : ∀ x : β ⊕ α,
      (⟨Sum.elim pwJ pα x, fun j ↦ match x with
        | .inl k => v (uParam k j) | .inr a => v (uArg a j)⟩ : I.PieceTuple M) ∈ I.domSet M wI :=
    fun | .inl k => hup k | .inr a => hua a
  have htr := I.realize_translateFormulaWith_iff hI (Sum.elim pwJ pα) ψ Fin.elim0
    (fun ⟨x, j⟩ ↦ match x with | .inl k => v (uParam k j) | .inr a => v (uArg a j))
    (fun i ↦ Fin.elim0 i.1) hu (fun i ↦ Fin.elim0 i)
  refine (iff_of_eq ?_).trans (htr.trans (iff_of_eq (congrArg₂ (fun u₁ u₂ ↦ ψ.Realize u₁ u₂) ?_
    (funext fun i ↦ Fin.elim0 i))))
  · congr 1
    ext (z | ⟨k | a, j⟩ | ⟨i, _⟩)
    · exact congrFun hvw z
    · rfl
    · rfl
    · exact Fin.elim0 i
  · ext (k | a) <;> rfl

private abbrev compParamTuples (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) : List (Fin J.paramDim → Fin I.numPieces) :=
  allPieceTuples I.numPieces J.paramDim

private def compGoodParam1 (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) {γ : Type*} (pw : Fin (compParamDim I J) → γ)
    (i : Fin (compParamTuples I J).length) : L₁.BoundedFormula γ 0 :=
  let pwJ := (compParamTuples I J)[i]
  let pwI := pw ∘ compParamW I J
  let c0 := pw (compParamC0 I J)
  listInf (List.ofFn fun k : Fin J.paramDim ↦ I.domAt pwI (pwJ k) (fun _ ↦ c0)) ⊓
    liftJFormula I pwJ Empty.elim pwI (fun _ _ ↦ c0) (fun e ↦ e.elim)
      (relabelFree Sum.inl J.paramFormula)

private def compTagMatch (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) {γ : Type*} (pw : Fin (compParamDim I J) → γ)
    (i : Fin (compParamTuples I J).length) : L₁.BoundedFormula γ 0 :=
  let pwJ := (compParamTuples I J)[i]
  let c0 := pw (compParamC0 I J)
  listInf (List.ofFn fun k : Fin J.paramDim ↦
    Term.var (Sum.inl (pw (compParamTag I J k (pwJ k)))) =' Term.var (Sum.inl c0))

private def compTagsValid (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) : L₁.BoundedFormula (Fin (compParamDim I J)) 0 :=
  let c0 := compParamC0 I J
  let c1 := compParamC1 I J
  (∼ (Term.var (Sum.inl c0) =' Term.var (Sum.inl c1))) ⊓
    listInf (List.ofFn fun k : Fin J.paramDim ↦
      listSup (List.ofFn fun p : Fin I.numPieces ↦
        (Term.var (Sum.inl (compParamTag I J k p)) =' Term.var (Sum.inl c0)) ⊓
          listInf (List.ofFn fun p' : Fin I.numPieces ↦
            if p' = p then ⊤
            else ∼ (Term.var (Sum.inl (compParamTag I J k p')) =' Term.var (Sum.inl c0))) ⊓
          I.domAt (compParamW I J) p (compParamCoord I J k p)))

private def compBranch (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) {γ : Type*} (pw : Fin (compParamDim I J) → γ)
    (mkBody : (pwJ : Fin J.paramDim → Fin I.numPieces) →
      (∀ k : Fin J.paramDim, Fin (I.dim (pwJ k)) → γ) → L₁.BoundedFormula γ 0) :
    L₁.BoundedFormula γ 0 :=
  let c0 := pw (compParamC0 I J)
  (allEqFormula ⊓
    listSup (List.ofFn fun i : Fin (compParamTuples I J).length ↦
      firstFormula (compGoodParam1 I J pw) i ⊓
        mkBody (compParamTuples I J)[i] (fun _ _ ↦ c0))) ⊔
  (∼ allEqFormula ⊓
    listSup (List.ofFn fun i : Fin (compParamTuples I J).length ↦
      firstFormula (compTagMatch I J pw) i ⊓
        mkBody (compParamTuples I J)[i] (fun k j ↦ pw (compParamCoord I J k _ j))))

private def compParamFormula (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) : L₁.BoundedFormula (Fin (compParamDim I J)) 0 :=
  relabelFree (compParamW I J) I.paramFormula ⊓
    ((allEqFormula ⊓
      listSup (List.ofFn fun i : Fin (compParamTuples I J).length ↦
        firstFormula (compGoodParam1 I J _root_.id) i)) ⊔
     (∼ allEqFormula ⊓ compTagsValid I J ⊓
      listSup (List.ofFn fun i : Fin (compParamTuples I J).length ↦
        firstFormula (compTagMatch I J _root_.id) i ⊓
          liftJFormula I (compParamTuples I J)[i] Empty.elim (compParamW I J)
            (fun k j ↦ compParamCoord I J k _ j) (fun e ↦ e.elim)
            (relabelFree Sum.inl J.paramFormula))))

private def unpackPieceArgs (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) {γ : Type*} (r : Fin (compPiecesList I J).length)
    (px : Fin (compDim I J r) → γ) :
    ∀ j : Fin (J.dim (compPieceAt I J r).1), Fin (I.dim ((compPieceAt I J r).2 j)) → γ :=
  fun j l ↦ px (sigmaDimEquiv (fun j' ↦ I.dim ((compPieceAt I J r).2 j')) ⟨j, l⟩)

private def sumElimArgs (I : L₁.PiecewiseInterpretation L₂) {α β γ : Type*}
    {f : α → Fin I.numPieces} {g : β → Fin I.numPieces}
    (uA : ∀ a, Fin (I.dim (f a)) → γ) (uB : ∀ b, Fin (I.dim (g b)) → γ) :
    ∀ x : α ⊕ β, Fin (I.dim (Sum.elim f g x)) → γ
  | .inl a, j => uA a j
  | .inr b, j => uB b j

private def compDomFormula (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    (r : Fin (compPiecesList I J).length) :
    L₁.BoundedFormula (Fin (compParamDim I J) ⊕ Fin (compDim I J r)) 0 :=
  let q := (compPieceAt I J r).1
  let ps := (compPieceAt I J r).2
  let pw := Sum.inl
  let px := unpackPieceArgs I J r Sum.inr
  listInf (List.ofFn fun j : Fin (J.dim q) ↦ I.domAt (pw ∘ compParamW I J) (ps j) (px j)) ⊓
    compBranch I J pw fun pwJ uParam ↦
      liftJFormula I pwJ ps (pw ∘ compParamW I J) uParam px (J.domFormula q)

private def compEqFormula (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    (r₁ r₂ : Fin (compPiecesList I J).length) :
    L₁.BoundedFormula
      (Fin (compParamDim I J) ⊕ (Fin (compDim I J r₁) ⊕ Fin (compDim I J r₂))) 0 :=
  let q₁ := (compPieceAt I J r₁).1; let ps₁ := (compPieceAt I J r₁).2
  let q₂ := (compPieceAt I J r₂).1; let ps₂ := (compPieceAt I J r₂).2
  let pw := Sum.inl
  let px := unpackPieceArgs I J r₁ (Sum.inr ∘ Sum.inl)
  let py := unpackPieceArgs I J r₂ (Sum.inr ∘ Sum.inr)
  compBranch I J pw fun pwJ uParam ↦
    liftJFormula I pwJ (Sum.elim ps₁ ps₂) (pw ∘ compParamW I J) uParam
      (sumElimArgs I px py) (J.eqFormula q₁ q₂)

private def compFunFormula (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {m : ℕ} (f : L₃.Functions m) (rs : Fin m → Fin (compPiecesList I J).length)
    (rOut : Fin (compPiecesList I J).length) :
    L₁.BoundedFormula (Fin (compParamDim I J) ⊕
      ((Σ i : Fin m, Fin (compDim I J (rs i))) ⊕ Fin (compDim I J rOut))) 0 :=
  let qs := fun i : Fin m ↦ (compPieceAt I J (rs i)).1
  let pss : ∀ i : Fin m, Fin (J.dim (qs i)) → Fin I.numPieces :=
    fun i ↦ (compPieceAt I J (rs i)).2
  let qOut := (compPieceAt I J rOut).1
  let psOut := (compPieceAt I J rOut).2
  let pw := Sum.inl
  let pArgs : ∀ a : Σ i : Fin m, Fin (J.dim (qs i)), Fin (I.dim (pss a.1 a.2)) →
      Fin (compParamDim I J) ⊕
        ((Σ i : Fin m, Fin (compDim I J (rs i))) ⊕ Fin (compDim I J rOut)) :=
    fun ⟨i, j⟩ ↦ unpackPieceArgs I J (rs i) (fun l ↦ Sum.inr (Sum.inl ⟨i, l⟩)) j
  let pOut := unpackPieceArgs I J rOut (Sum.inr ∘ Sum.inr)
  compBranch I J pw fun pwJ uParam ↦
    liftJFormula I pwJ (Sum.elim (fun a : Σ i, Fin (J.dim (qs i)) ↦ pss a.1 a.2) psOut)
      (pw ∘ compParamW I J) uParam (sumElimArgs I pArgs pOut) (J.funFormula f qs qOut)

private def compRelFormula (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {m : ℕ} (R : L₃.Relations m) (rs : Fin m → Fin (compPiecesList I J).length) :
    L₁.BoundedFormula (Fin (compParamDim I J) ⊕
      (Σ i : Fin m, Fin (compDim I J (rs i)))) 0 :=
  let qs := fun i : Fin m ↦ (compPieceAt I J (rs i)).1
  let pss : ∀ i : Fin m, Fin (J.dim (qs i)) → Fin I.numPieces :=
    fun i ↦ (compPieceAt I J (rs i)).2
  let pw := Sum.inl
  let pArgs : ∀ a : Σ i : Fin m, Fin (J.dim (qs i)), Fin (I.dim (pss a.1 a.2)) →
      Fin (compParamDim I J) ⊕ (Σ i : Fin m, Fin (compDim I J (rs i))) :=
    fun ⟨i, j⟩ ↦ unpackPieceArgs I J (rs i) (fun l ↦ Sum.inr ⟨i, l⟩) j
  compBranch I J pw fun pwJ uParam ↦
    liftJFormula I pwJ (fun a : Σ i, Fin (J.dim (qs i)) ↦ pss a.1 a.2)
      (pw ∘ compParamW I J) uParam pArgs (J.relFormula R qs)

/-- Composite piecewise interpretation `I.comp J : L₁.PiecewiseInterpretation L₃` of
`I : L₁.PiecewiseInterpretation L₂` and `J : L₂.PiecewiseInterpretation L₃`. -/
def comp (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃) :
    L₁.PiecewiseInterpretation L₃ where
  numPieces := (compPiecesList I J).length
  dim := compDim I J
  paramDim := compParamDim I J
  paramFormula := compParamFormula I J
  domFormula := compDomFormula I J
  eqFormula := compEqFormula I J
  funFormula := compFunFormula I J
  relFormula := compRelFormula I J

/-- Number of pieces in `I.comp J`. -/
@[simp, grind =] lemma comp_numPieces (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) :
    (I.comp J).numPieces = (compPiecesList I J).length := by rfl

/-- Dimension of piece `r` in `I.comp J`. -/
@[simp, grind =] lemma comp_dim (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) (r : Fin (I.comp J).numPieces) :
    (I.comp J).dim r = compDim I J (Fin.cast (comp_numPieces I J) r) := by rfl

/-- Parameter dimension of `I.comp J`. -/
@[simp, grind =] lemma comp_paramDim (I : L₁.PiecewiseInterpretation L₂)
    (J : L₂.PiecewiseInterpretation L₃) :
    (I.comp J).paramDim =
      I.paramDim + 2 + J.paramDim * I.numPieces + J.paramDim * sumFin I.dim := by rfl

private lemma realize_compGoodParam1_iff {M : Type w} [L₁.Structure M]
    (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {γ : Type*} (pw : Fin (compParamDim I J) → γ) (v : γ → M)
    {wK : Fin (compParamDim I J) → M} (hvp : v ∘ pw = wK)
    (i : Fin (compParamTuples I J).length) :
    (compGoodParam1 I J pw i).Realize v default ↔
      (compGoodParam1 I J _root_.id i).Realize wK default := by
  have hpw : ∀ a, v (pw a) = wK a := congrFun hvp
  have hpwW : v ∘ (pw ∘ compParamW I J) = wK ∘ compParamW I J := by
    rw [← Function.comp_assoc, hvp]
  dsimp only [compGoodParam1, _root_.id]
  simp only [realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_domAt, liftJFormula, realize_relabelFree, hpwW, hpw,
    Function.id_comp]
  refine and_congr Iff.rfl (iff_of_eq (congrArg (fun u ↦ BoundedFormula.Realize _ u default) ?_))
  ext (z | ⟨k | e, j⟩ | ⟨a, _⟩)
  · exact congrFun hpwW z
  · exact hpw _
  · exact e.elim
  · exact Fin.elim0 a

private lemma realize_compTagMatch_iff {M : Type w} [L₁.Structure M]
    (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {γ : Type*} (pw : Fin (compParamDim I J) → γ) (v : γ → M)
    {wK : Fin (compParamDim I J) → M} (hvp : v ∘ pw = wK)
    (i : Fin (compParamTuples I J).length) :
    (compTagMatch I J pw i).Realize v default ↔
      (compTagMatch I J _root_.id i).Realize wK default := by
  have hpw : ∀ a, v (pw a) = wK a := congrFun hvp
  dsimp only [compTagMatch, _root_.id]
  simp only [realize_listInf, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    realize_bdEqual, Term.realize_var, Sum.elim_inl, hpw]

private lemma compParam_branch_iff {M : Type w} {Q : Type*} [L₁.Structure M] [L₂.Structure Q]
    (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {wK : Fin (compParamDim I J) → M} {πI : I.PieceTuple M → Q}
    (hI : I.InterpretsAt M Q (wK ∘ compParamW I J) πI)
    (cond : ∀ {γ : Type} (_pw : Fin (compParamDim I J) → γ)
      (_i : Fin (compParamTuples I J).length), L₁.BoundedFormula γ 0)
    (uFn : ∀ {γ : Type} (_pw : Fin (compParamDim I J) → γ)
      (pwJ : Fin J.paramDim → Fin I.numPieces) (k : Fin J.paramDim), Fin (I.dim (pwJ k)) → γ)
    (i₀ : Fin (compParamTuples I J).length)
    (hfirst : (firstFormula (cond _root_.id) i₀).Realize wK default)
    (hcond_iff : ∀ {γ : Type} (pw : Fin (compParamDim I J) → γ) (v : γ → M),
      v ∘ pw = wK → ∀ j, (cond pw j).Realize v default ↔ (cond _root_.id j).Realize wK default)
    (hu_eq : ∀ {γ : Type} (pw : Fin (compParamDim I J) → γ) (v : γ → M),
      v ∘ pw = wK → ∀ pwJ k j, v (uFn pw pwJ k j) = wK (uFn _root_.id pwJ k j))
    (hdomJ : ∀ k : Fin J.paramDim,
      (⟨(compParamTuples I J)[i₀] k, fun j ↦ wK (uFn _root_.id _ k j)⟩ : I.PieceTuple M) ∈
        I.domSet M (wK ∘ compParamW I J))
    {α γ : Type} (pα : α → Fin I.numPieces) (pw : Fin (compParamDim I J) → γ)
    (uArg : ∀ a : α, Fin (I.dim (pα a)) → γ)
    (ψ : L₂.BoundedFormula (Fin J.paramDim ⊕ α) 0) (v : γ → M) (hvp : v ∘ pw = wK)
    (hua : ∀ a, (⟨pα a, fun j ↦ v (uArg a j)⟩ : I.PieceTuple M) ∈
      I.domSet M (wK ∘ compParamW I J)) :
    (listSup (List.ofFn fun i : Fin (compParamTuples I J).length ↦
      firstFormula (cond pw) i ⊓
        liftJFormula I (compParamTuples I J)[i] pα (pw ∘ compParamW I J)
          (uFn pw _) uArg ψ)).Realize v default ↔
      ψ.Realize (Sum.elim (fun k ↦ πI ⟨(compParamTuples I J)[i₀] k,
        fun j ↦ wK (uFn _root_.id _ k j)⟩)
        (fun a ↦ πI ⟨pα a, fun j ↦ v (uArg a j)⟩)) default := by
  have hvpW : v ∘ (pw ∘ compParamW I J) = wK ∘ compParamW I J := by rw [← Function.comp_assoc, hvp]
  have hfirst_congr : ∀ j, (firstFormula (cond pw) j).Realize v default ↔
      (firstFormula (cond _root_.id) j).Realize wK default := fun j ↦ by
    simp only [realize_firstFormula_iff, hcond_iff pw v hvp]
  have hdom' : ∀ i (_ : i = i₀) k,
      (⟨(compParamTuples I J)[i] k, fun j ↦ v (uFn pw _ k j)⟩ : I.PieceTuple M) ∈
        I.domSet M (wK ∘ compParamW I J) := by
    intro i hi k
    subst hi
    simpa [show (fun j ↦ v (uFn pw _ k j)) = fun j ↦ wK (uFn _root_.id _ k j) from
      funext fun j ↦ hu_eq pw v hvp _ k j] using hdomJ k
  have harg : ∀ {i} (_ : i = i₀),
      Sum.elim (fun k ↦ πI ⟨(compParamTuples I J)[i] k, fun j ↦ v (uFn pw _ k j)⟩)
        (fun a ↦ πI ⟨pα a, fun j ↦ v (uArg a j)⟩) =
      Sum.elim (fun k ↦ πI ⟨(compParamTuples I J)[i₀] k, fun j ↦ wK (uFn _root_.id _ k j)⟩)
        (fun a ↦ πI ⟨pα a, fun j ↦ v (uArg a j)⟩) := by
    rintro i rfl; ext (k | a)
    · simp only [Sum.elim_inl]; congr 2; exact funext fun j ↦ hu_eq pw v hvp _ k j
    · rfl
  constructor
  · intro hs; rw [realize_listSup] at hs
    obtain ⟨_, hm, hbi⟩ := hs; rw [List.mem_ofFn] at hm; obtain ⟨i, rfl⟩ := hm
    rw [realize_inf] at hbi
    have heqi := realize_firstFormula_unique ((hfirst_congr i).mp hbi.1) hfirst
    have hlift := (realize_liftJFormula_iff I hI ((compParamTuples I J)[i]) pα
      (pw ∘ compParamW I J) (uFn pw _) uArg ψ v hvpW (hdom' i heqi) hua).mp hbi.2
    exact (congrArg (fun u ↦ ψ.Realize u default) (harg heqi)).mp hlift
  · intro hψ; rw [realize_listSup]
    refine ⟨_, List.mem_ofFn.mpr ⟨i₀, rfl⟩, realize_inf.mpr ⟨(hfirst_congr i₀).mpr hfirst, ?_⟩⟩
    exact (realize_liftJFormula_iff I hI ((compParamTuples I J)[i₀]) pα (pw ∘ compParamW I J)
      (uFn pw _) uArg ψ v hvpW (hdom' i₀ rfl) hua).mpr
      ((congrArg (fun u ↦ ψ.Realize u default) (harg rfl)).mpr hψ)

private lemma compParam_extract {M : Type w} {Q : Type*} [L₁.Structure M] [L₂.Structure Q]
    (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {wK : Fin (compParamDim I J) → M} {πI : I.PieceTuple M → Q}
    (hI : I.InterpretsAt M Q (wK ∘ compParamW I J) πI)
    (hwK : (compParamFormula I J).Realize wK default) :
    ∃ (pwJ : Fin J.paramDim → Fin I.numPieces)
      (uJ : ∀ k : Fin J.paramDim, Fin (I.dim (pwJ k)) → M),
      (∀ k, (⟨pwJ k, uJ k⟩ : I.PieceTuple M) ∈ I.domSet M (wK ∘ compParamW I J)) ∧
      J.paramFormula.Realize (fun k ↦ πI ⟨pwJ k, uJ k⟩) default ∧
      (∀ {α γ : Type} (pα : α → Fin I.numPieces) (pw : Fin (compParamDim I J) → γ)
        (uArg : ∀ a : α, Fin (I.dim (pα a)) → γ)
        (ψ : L₂.BoundedFormula (Fin J.paramDim ⊕ α) 0) (v : γ → M),
        v ∘ pw = wK →
        (∀ a, (⟨pα a, fun j ↦ v (uArg a j)⟩ : I.PieceTuple M) ∈
          I.domSet M (wK ∘ compParamW I J)) →
        ((compBranch I J pw fun pwJ' uParam ↦
            liftJFormula I pwJ' pα (pw ∘ compParamW I J) uParam uArg ψ).Realize v default ↔
          ψ.Realize (Sum.elim (fun k ↦ πI ⟨pwJ k, uJ k⟩)
            (fun a ↦ πI ⟨pα a, fun j ↦ v (uArg a j)⟩)) default)) := by
  have hK := hwK; dsimp only [compParamFormula] at hK; rw [realize_inf, realize_sup] at hK
  rcases hK.2 with hLeft | hRight
  · rw [realize_inf, realize_allEqFormula_iff, realize_listSup] at hLeft
    obtain ⟨hAll, _, hmem, hfirst⟩ := hLeft
    rw [List.mem_ofFn] at hmem; obtain ⟨i₀, rfl⟩ := hmem
    have hi₀ := (realize_firstFormula_iff.mp hfirst).1
    dsimp only [compGoodParam1, _root_.id] at hi₀; rw [realize_inf, realize_listInf] at hi₀
    have hdomJ : ∀ k : Fin J.paramDim,
        (⟨(compParamTuples I J)[i₀] k, fun _ ↦ wK (compParamC0 I J)⟩ : I.PieceTuple M) ∈
          I.domSet M (wK ∘ compParamW I J) := fun k ↦ by
      have hm := hi₀.1 _ (List.mem_ofFn.mpr ⟨k, rfl⟩); rwa [realize_domAt, Function.id_comp] at hm
    have hparJ : J.paramFormula.Realize
        (fun k ↦ πI ⟨(compParamTuples I J)[i₀] k, fun _ ↦ wK (compParamC0 I J)⟩) default := by
      have hr := (realize_liftJFormula_iff I hI ((compParamTuples I J)[i₀]) Empty.elim
        (compParamW I J) (fun _ _ ↦ compParamC0 I J) (fun e ↦ e.elim)
        (relabelFree Sum.inl J.paramFormula) wK rfl hdomJ (fun e ↦ e.elim)).mp
        (by simpa only [Function.id_comp] using hi₀.2)
      rw [realize_relabelFree] at hr; simpa [Function.comp_def] using hr
    refine ⟨(compParamTuples I J)[i₀], fun _ _ ↦ wK (compParamC0 I J), hdomJ, hparJ, ?_⟩
    intro α γ pα pw uArg ψ v hvp hua
    have hb := compParam_branch_iff I J hI (compGoodParam1 I J)
      (fun pw _ _ _ ↦ pw (compParamC0 I J))
      i₀ hfirst (fun pw v hvp ↦ realize_compGoodParam1_iff I J pw v hvp)
      (fun pw v hvp _ _ _ ↦ congrFun hvp _) hdomJ pα pw uArg ψ v hvp hua
    dsimp only [compBranch]; simp only [realize_sup, realize_inf, realize_not,
      realize_allEqFormula_iff, hAll, true_and, not_true_eq_false, false_and, or_false]; exact hb
  · rw [realize_inf, realize_inf, realize_not, realize_allEqFormula_iff, realize_listSup] at hRight
    obtain ⟨⟨hNotAll, htags⟩, _, hmem, hpair⟩ := hRight
    rw [List.mem_ofFn] at hmem; obtain ⟨i₀, rfl⟩ := hmem
    rw [realize_inf] at hpair; have hfirst := hpair.1
    dsimp only [compTagsValid] at htags; rw [realize_inf, realize_listInf] at htags
    have hdomJ : ∀ k : Fin J.paramDim,
        (⟨(compParamTuples I J)[i₀] k,
          fun j ↦ wK (compParamCoord I J k _ j)⟩ : I.PieceTuple M) ∈
          I.domSet M (wK ∘ compParamW I J) := fun k ↦ by
      have hm := (realize_firstFormula_iff.mp hfirst).1
      dsimp only [compTagMatch] at hm; rw [realize_listInf] at hm
      have htag_k := hm _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
      simp only [realize_bdEqual, Term.realize_var, Sum.elim_inl] at htag_k
      have hk := htags.2 _ (List.mem_ofFn.mpr ⟨k, rfl⟩); rw [realize_listSup] at hk
      obtain ⟨_, hpm, hp⟩ := hk; rw [List.mem_ofFn] at hpm; obtain ⟨p, rfl⟩ := hpm
      simp only [realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, realize_bdEqual, Term.realize_var, Sum.elim_inl] at hp
      have hpeq : p = (compParamTuples I J)[i₀] k := by
        by_contra hne
        have hnot := hp.1.2 ((compParamTuples I J)[i₀] k)
        simp only [Ne.symm hne, ↓reduceIte, realize_not, realize_bdEqual, Term.realize_var,
          Sum.elim_inl] at hnot
        exact hnot htag_k
      subst hpeq; simpa [realize_domAt] using hp.2
    have hparJ : J.paramFormula.Realize
        (fun k ↦ πI ⟨(compParamTuples I J)[i₀] k, fun j ↦ wK (compParamCoord I J k _ j)⟩)
        default := by
      have hr := (realize_liftJFormula_iff I hI ((compParamTuples I J)[i₀]) Empty.elim
        (compParamW I J) (fun k j ↦ compParamCoord I J k _ j) (fun e ↦ e.elim)
        (relabelFree Sum.inl J.paramFormula) wK rfl hdomJ (fun e ↦ e.elim)).mp hpair.2
      rw [realize_relabelFree] at hr; simpa [Function.comp_def] using hr
    refine ⟨(compParamTuples I J)[i₀], fun k j ↦ wK (compParamCoord I J k _ j), hdomJ, hparJ, ?_⟩
    intro α γ pα pw uArg ψ v hvp hua
    have hb := compParam_branch_iff I J hI (compTagMatch I J)
      (fun pw _ k j ↦ pw (compParamCoord I J k _ j)) i₀ hfirst
      (fun pw v hvp ↦ realize_compTagMatch_iff I J pw v hvp)
      (fun pw v hvp _ _ _ ↦ congrFun hvp _) hdomJ pα pw uArg ψ v hvp hua
    dsimp only [compBranch]; simp only [realize_sup, realize_inf, realize_not,
      realize_allEqFormula_iff, hNotAll, false_and, not_false_eq_true, true_and, false_or]; exact hb

private lemma pieceTuple_ext {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    {I : L.PiecewiseInterpretation L'} {M : Type w} {a b : I.PieceTuple M}
    (h1 : a.1 = b.1) (h2 : ∀ j, a.2 j = b.2 (Fin.cast (congrArg I.dim h1) j)) : a = b := by
  rcases a with ⟨p, f⟩; rcases b with ⟨q, g⟩; dsimp at h1 h2; subst h1
  congr 1; funext j; exact h2 j

private lemma compPieceAt_snd_eq {I : L₁.PiecewiseInterpretation L₂}
    {J : L₂.PiecewiseInterpretation L₃} {r : Fin (compPiecesList I J).length}
    {q : Fin J.numPieces} {ps : Fin (J.dim q) → Fin I.numPieces}
    (hr : compPieceAt I J r = ⟨q, ps⟩) (j : Fin (J.dim (compPieceAt I J r).1)) :
    (compPieceAt I J r).2 j = ps (Fin.cast (congrArg J.dim (congrArg Sigma.fst hr)) j) := by
  generalize compPieceAt I J r = u at hr j; subst hr; rfl

private lemma comp_interpretsAt {M : Type w} {Q₁ Q₂ : Type*}
    [L₁.Structure M] [L₂.Structure Q₁] [L₃.Structure Q₂]
    (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {wK : Fin (I.comp J).paramDim → M} {πI : I.PieceTuple M → Q₁}
    (hI : I.InterpretsAt M Q₁ (wK ∘ compParamW I J) πI)
    {wJ : Fin J.paramDim → Q₁} {πJ : J.PieceTuple Q₁ → Q₂}
    (hbranch : ∀ {α γ : Type} (pα : α → Fin I.numPieces) (pw : Fin (compParamDim I J) → γ)
      (uArg : ∀ a : α, Fin (I.dim (pα a)) → γ)
      (ψ : L₂.BoundedFormula (Fin J.paramDim ⊕ α) 0) (v : γ → M), v ∘ pw = wK →
      (∀ a, (⟨pα a, fun j ↦ v (uArg a j)⟩ : I.PieceTuple M) ∈ I.domSet M (wK ∘ compParamW I J)) →
      ((compBranch I J pw fun pwJ' uParam ↦
          liftJFormula I pwJ' pα (pw ∘ compParamW I J) uParam uArg ψ).Realize v default ↔
        ψ.Realize (Sum.elim wJ (fun a ↦ πI ⟨pα a, fun j ↦ v (uArg a j)⟩)) default))
    (hJ : J.InterpretsAt Q₁ Q₂ wJ πJ) :
    (I.comp J).InterpretsAt M Q₂ wK fun x ↦
      πJ ⟨(compPieceAt I J x.1).1, fun j ↦
        πI ⟨(compPieceAt I J x.1).2 j,
          fun l ↦ x.2 (sigmaDimEquiv (fun j' ↦ I.dim ((compPieceAt I J x.1).2 j')) ⟨j, l⟩)⟩⟩ := by
  let wI := wK ∘ compParamW I J
  let liftPt : (I.comp J).PieceTuple M → J.PieceTuple Q₁ := fun x ↦
    ⟨(compPieceAt I J x.1).1, fun j ↦
      πI ⟨(compPieceAt I J x.1).2 j,
        fun l ↦ x.2 (sigmaDimEquiv (fun j' ↦ I.dim ((compPieceAt I J x.1).2 j')) ⟨j, l⟩)⟩⟩
  have hmem_dom : ∀ x : (I.comp J).PieceTuple M, x ∈ (I.comp J).domSet M wK ↔
      (∀ j : Fin (J.dim (compPieceAt I J x.1).1),
        (⟨(compPieceAt I J x.1).2 j, fun l ↦ x.2 (sigmaDimEquiv _ ⟨j, l⟩)⟩ : I.PieceTuple M) ∈
          I.domSet M wI) ∧ liftPt x ∈ J.domSet Q₁ wJ := by
    rintro ⟨r, x⟩; rw [mem_domSet_iff]; dsimp only [comp, compDomFormula]
    rw [realize_inf, realize_listInf]
    have hdom_all : (∀ φ ∈ List.ofFn fun j : Fin (J.dim (compPieceAt I J r).1) ↦
          I.domAt (Sum.inl ∘ compParamW I J) ((compPieceAt I J r).2 j)
            (unpackPieceArgs I J r Sum.inr j), φ.Realize (Sum.elim wK x) default) ↔
        ∀ j : Fin (J.dim (compPieceAt I J r).1), (⟨(compPieceAt I J r).2 j,
          fun l ↦ x (sigmaDimEquiv _ ⟨j, l⟩)⟩ : I.PieceTuple M) ∈ I.domSet M wI := by
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, realize_domAt]; rfl
    rw [hdom_all, mem_domSet_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hbranch _ Sum.inl _ _ _ rfl h1).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, (hbranch _ Sum.inl _ _ _ rfl h1).mpr h2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b; obtain ⟨⟨q, y⟩, hy, rfl⟩ := hJ.surjOn_dom b
    choose z hzd hzπ using fun j : Fin (J.dim q) ↦ hI.surjOn_dom (y j)
    obtain ⟨r, hr⟩ := exists_compPieceAt I J q fun j ↦ (z j).1
    have hq : (compPieceAt I J r).1 = q := congrArg Sigma.fst hr
    let x : Fin (sumFin fun j' : Fin (J.dim (compPieceAt I J r).1) ↦
        I.dim ((compPieceAt I J r).2 j')) → M := fun a ↦
      let ⟨j, l⟩ := (sigmaDimEquiv (fun j' ↦ I.dim ((compPieceAt I J r).2 j'))).symm a
      (z (Fin.cast (congrArg J.dim hq) j)).2 (Fin.cast (congrArg I.dim (compPieceAt_snd_eq hr j)) l)
    have hx_eq : ∀ j : Fin (J.dim (compPieceAt I J r).1), (⟨(compPieceAt I J r).2 j,
          fun l ↦ x (sigmaDimEquiv _ ⟨j, l⟩)⟩ : I.PieceTuple M) =
          z (Fin.cast (congrArg J.dim hq) j) := fun j ↦
      pieceTuple_ext (compPieceAt_snd_eq hr j) fun l ↦ by
        dsimp only [x]
        have he := (sigmaDimEquiv (fun j' ↦ I.dim ((compPieceAt I J r).2 j'))).symm_apply_apply
          ⟨j, l⟩
        rcases hval : (sigmaDimEquiv (fun j' ↦ I.dim ((compPieceAt I J r).2 j'))).symm
            ((sigmaDimEquiv (fun j' ↦ I.dim ((compPieceAt I J r).2 j'))) ⟨j, l⟩) with ⟨j', l'⟩
        rw [hval] at he; cases he; rfl
    have hlift : liftPt ⟨r, x⟩ = ⟨q, y⟩ := pieceTuple_ext hq fun j ↦ by
      change πI ⟨(compPieceAt I J r).2 j, fun l ↦ x (sigmaDimEquiv _ ⟨j, l⟩)⟩ = _
      rw [hx_eq j, hzπ]
    exact ⟨⟨r, x⟩, (hmem_dom ⟨r, x⟩).mpr ⟨fun j ↦ (hx_eq j) ▸ hzd _, hlift.symm ▸ hy⟩,
      congrArg πJ hlift⟩
  · intro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ ha₁ ha₂
    obtain ⟨ha₁_I, ha₁_J⟩ := (hmem_dom _).mp ha₁; obtain ⟨ha₂_I, ha₂_J⟩ := (hmem_dom _).mp ha₂
    dsimp only [comp, compEqFormula]
    refine (hbranch _ Sum.inl _ (J.eqFormula (compPieceAt I J r₁).1 (compPieceAt I J r₂).1)
      (Sum.elim wK (Sum.elim x₁ x₂)) rfl
      (fun | .inl j => ha₁_I j | .inr j => ha₂_I j)).trans ?_
    exact (iff_of_eq (congrArg (fun u ↦ (J.eqFormula _ _).Realize u default)
      (by ext (k | (j | j)) <;> rfl))).trans (hJ.eqFormula_iff ha₁_J ha₂_J)
  · intro m f zs ⟨rOut, yOut⟩ hzs hy
    have hzs_I := fun i ↦ ((hmem_dom (zs i)).mp (hzs i)).1
    obtain ⟨hy_I, hy_J⟩ := (hmem_dom _).mp hy
    dsimp only [comp, compFunFormula]
    let pArgs : ∀ a : Σ i : Fin m, Fin (J.dim (compPieceAt I J (zs i).1).1),
        Fin (I.dim ((compPieceAt I J (zs a.1).1).2 a.2)) →
          Fin (compParamDim I J) ⊕
            ((Σ i : Fin m, Fin (compDim I J (zs i).1)) ⊕ Fin (compDim I J rOut)) :=
      fun ⟨i, j⟩ ↦ unpackPieceArgs I J (zs i).1 (fun l' ↦ Sum.inr (Sum.inl ⟨i, l'⟩)) j
    let pOut : ∀ j : Fin (J.dim (compPieceAt I J rOut).1),
        Fin (I.dim ((compPieceAt I J rOut).2 j)) →
          Fin (compParamDim I J) ⊕
            ((Σ i : Fin m, Fin (compDim I J (zs i).1)) ⊕ Fin (compDim I J rOut)) :=
      unpackPieceArgs I J rOut (Sum.inr ∘ Sum.inr)
    let v0 := Sum.elim wK (Sum.elim (fun a : Σ i, Fin (compDim I J (zs i).1) ↦ (zs a.1).2 a.2)
      yOut)
    refine (hbranch _ Sum.inl _ (J.funFormula f (fun i ↦ (compPieceAt I J (zs i).1).1)
        (compPieceAt I J rOut).1) v0 rfl
        (fun | .inl ⟨i, j⟩ => hzs_I i j | .inr j => hy_I j :
          ∀ a, (⟨_, fun l ↦ v0 (sumElimArgs I pArgs pOut a l)⟩ : I.PieceTuple M) ∈
            I.domSet M wI)).trans ?_
    exact (iff_of_eq (congrArg (fun u ↦ (J.funFormula f _ _).Realize u default)
      (by ext (k | (⟨i, j⟩ | j)) <;> rfl))).trans
      (hJ.funFormula_iff f (fun i ↦ liftPt (zs i)) (liftPt ⟨rOut, yOut⟩)
        (fun i ↦ ((hmem_dom (zs i)).mp (hzs i)).2) hy_J)
  · intro m R zs hzs
    have hzs_I := fun i ↦ ((hmem_dom (zs i)).mp (hzs i)).1
    dsimp only [comp, compRelFormula]
    refine (hbranch _ Sum.inl _ (J.relFormula R (fun i ↦ (compPieceAt I J (zs i).1).1))
      (Sum.elim wK (fun a : Σ i, Fin (compDim I J (zs i).1) ↦ (zs a.1).2 a.2)) rfl
      (fun ⟨i, j⟩ ↦ hzs_I i j)).trans ?_
    exact (iff_of_eq (congrArg (fun u ↦ (J.relFormula R _).Realize u default)
      (by ext (k | ⟨i, j⟩) <;> rfl))).trans
      (hJ.relFormula_iff R (fun i ↦ liftPt (zs i)) fun i ↦ ((hmem_dom (zs i)).mp (hzs i)).2)

private lemma exists_compParam_of_interprets {M : Type w} {Q₁ : Type*}
    [L₁.Structure M] [Nonempty M] [L₂.Structure Q₁]
    (I : L₁.PiecewiseInterpretation L₂) (J : L₂.PiecewiseInterpretation L₃)
    {wI : Fin I.paramDim → M} {πI : I.PieceTuple M → Q₁}
    (hI : I.InterpretsAt M Q₁ wI πI) (hwI : I.paramFormula.Realize wI default)
    {wJ : Fin J.paramDim → Q₁} (hwJ : J.paramFormula.Realize wJ default) :
    ∃ wK : Fin (compParamDim I J) → M, (compParamFormula I J).Realize wK default := by
  classical
  choose z hzd hzπ using fun k : Fin J.paramDim ↦ hI.surjOn_dom (wJ k)
  let pwJ : Fin J.paramDim → Fin I.numPieces := fun k ↦ (z k).1
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (mem_allPieceTuples pwJ)
  let i₀ : Fin (compParamTuples I J).length := ⟨idx, hidx⟩
  have hi₀_eq : (compParamTuples I J)[i₀] = pwJ := hget
  by_cases hsub : Subsingleton M
  · let wK : Fin (compParamDim I J) → M := fun _ ↦ Classical.arbitrary M
    have hwK_W : wK ∘ compParamW I J = wI := Subsingleton.elim _ _
    have hp_eq : ∀ k : Fin J.paramDim,
        (⟨(compParamTuples I J)[i₀] k, fun _ ↦ wK (compParamC0 I J)⟩ : I.PieceTuple M) = z k :=
      fun k ↦ pieceTuple_ext (congrFun hi₀_eq k) fun _ ↦ Subsingleton.elim _ _
    have hdomJ : ∀ k : Fin J.paramDim,
        (⟨(compParamTuples I J)[i₀] k, fun _ ↦ wK (compParamC0 I J)⟩ : I.PieceTuple M) ∈
          I.domSet M wI := fun k ↦ (hp_eq k) ▸ hzd k
    have hgood : (compGoodParam1 I J _root_.id i₀).Realize wK default := by
      dsimp only [compGoodParam1, _root_.id]; rw [realize_inf, realize_listInf]
      refine ⟨fun φ hφ ↦ ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hφ
        rw [realize_domAt, Function.id_comp, hwK_W]; exact hdomJ k
      · rw [Function.id_comp, realize_liftJFormula_iff I hI ((compParamTuples I J)[i₀]) Empty.elim
          (compParamW I J) (fun _ _ ↦ compParamC0 I J) (fun e ↦ e.elim)
          (relabelFree Sum.inl J.paramFormula) wK hwK_W hdomJ (fun e ↦ e.elim), realize_relabelFree]
        exact (iff_of_eq (congrArg (fun u ↦ J.paramFormula.Realize u default)
          (funext fun k ↦ show πI _ = wJ k by rw [hp_eq k, hzπ k]))).mpr hwJ
    obtain ⟨i₁, hi₁⟩ := exists_realize_firstFormula ⟨i₀, hgood⟩
    refine ⟨wK, ?_⟩; dsimp only [compParamFormula]
    rw [realize_inf, realize_relabelFree, hwK_W, realize_sup, realize_inf,
      realize_allEqFormula_iff, realize_listSup]
    exact ⟨hwI, Or.inl ⟨hsub, _, List.mem_ofFn.mpr ⟨i₁, rfl⟩, hi₁⟩⟩
  · obtain ⟨c₀, c₁, hne⟩ := (not_subsingleton_iff_nontrivial.mp hsub).exists_pair_ne
    let f : Fin I.paramDim ⊕ Fin 2 ⊕ (Fin J.paramDim × Fin I.numPieces) ⊕
        (Fin J.paramDim × Σ p : Fin I.numPieces, Fin (I.dim p)) → M
      | .inl k => wI k | .inr (.inl a) => if a = 0 then c₀ else c₁
      | .inr (.inr (.inl (k, p))) => if p = pwJ k then c₀ else c₁
      | .inr (.inr (.inr (k, ⟨p, j⟩))) =>
        if h : p = pwJ k then (z k).2 (Fin.cast (congrArg I.dim h) j) else c₀
    let wK : Fin (compParamDim I J) → M := f ∘ (compParamEquiv I J).symm
    have hwK_W : wK ∘ compParamW I J = wI := by ext k; simp [wK, compParamW, f]
    have hwK_c0 : wK (compParamC0 I J) = c₀ := by simp [wK, compParamC0, f]
    have hwK_c1 : wK (compParamC1 I J) = c₁ := by simp [wK, compParamC1, f]
    have hwK_tag : ∀ k p, wK (compParamTag I J k p) = if p = pwJ k then c₀ else c₁ := fun k p ↦ by
      simp [wK, compParamTag, f]
    have hwK_coord : ∀ k p j, wK (compParamCoord I J k p j) =
        if h : p = pwJ k then (z k).2 (Fin.cast (congrArg I.dim h) j) else c₀ := fun k p j ↦ by
      simp [wK, compParamCoord, f]
    have htags : (compTagsValid I J).Realize wK default := by
      dsimp only [compTagsValid]
      rw [realize_inf, realize_not, realize_bdEqual, realize_listInf]
      simp only [Term.realize_var, Sum.elim_inl, hwK_c0, hwK_c1, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, realize_listSup]
      refine ⟨hne, fun k ↦ ⟨_, ⟨pwJ k, rfl⟩, ?_⟩⟩
      rw [realize_inf, realize_inf, realize_bdEqual, realize_listInf]
      refine ⟨⟨by simp [Term.realize_var, Sum.elim_inl, hwK_tag, hwK_c0], fun φ hφ ↦ ?_⟩, ?_⟩
      · obtain ⟨p', rfl⟩ := List.mem_ofFn.mp hφ
        by_cases hp' : p' = pwJ k
        · simp [hp']
        · simp [hp', realize_not, realize_bdEqual, Term.realize_var, hwK_tag, hwK_c0, hne.symm]
      · rw [realize_domAt, hwK_W]
        have hz_k : (⟨pwJ k, fun j ↦ wK (compParamCoord I J k (pwJ k) j)⟩ : I.PieceTuple M) =
            z k := pieceTuple_ext rfl fun j ↦ by simp [hwK_coord]
        simpa [hz_k] using hzd k
    have hmatch : (compTagMatch I J _root_.id i₀).Realize wK default := by
      dsimp only [compTagMatch, _root_.id]; rw [realize_listInf]; intro φ hφ
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hφ
      simp [realize_bdEqual, Term.realize_var, hwK_tag, hwK_c0, congrFun hi₀_eq k]
    obtain ⟨i₁, hi₁⟩ := exists_realize_firstFormula ⟨i₀, hmatch⟩
    have hi₁_eq : (compParamTuples I J)[i₁] = pwJ := funext fun k ↦ by
      have hm := (realize_firstFormula_iff.mp hi₁).1; dsimp only [compTagMatch, _root_.id] at hm
      have hk := (realize_listInf _ _ _).mp hm _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
      simp only [realize_bdEqual, Term.realize_var, Sum.elim_inl, hwK_tag, hwK_c0] at hk
      split_ifs at hk with heq <;> [exact heq; exact False.elim (hne.symm hk)]
    have hz_k : ∀ k, (⟨(compParamTuples I J)[i₁] k,
        fun j ↦ wK (compParamCoord I J k _ j)⟩ : I.PieceTuple M) = z k := fun k ↦
      pieceTuple_ext (congrFun hi₁_eq k) fun j ↦ by
        dsimp only; rw [hwK_coord]
        split_ifs with h <;> [rfl; exact False.elim (h (congrFun hi₁_eq k))]
    have hdomJ : ∀ k : Fin J.paramDim,
        (⟨(compParamTuples I J)[i₁] k, fun j ↦ wK (compParamCoord I J k _ j)⟩ : I.PieceTuple M) ∈
          I.domSet M wI := fun k ↦ (hz_k k) ▸ hzd k
    have hparJ : (liftJFormula I (compParamTuples I J)[i₁] Empty.elim (compParamW I J)
        (fun k j ↦ compParamCoord I J k _ j) (fun e ↦ e.elim)
        (relabelFree Sum.inl J.paramFormula)).Realize wK default := by
      rw [realize_liftJFormula_iff I hI ((compParamTuples I J)[i₁]) Empty.elim (compParamW I J)
        (fun k j ↦ compParamCoord I J k _ j) (fun e ↦ e.elim)
        (relabelFree Sum.inl J.paramFormula) wK hwK_W hdomJ (fun e ↦ e.elim), realize_relabelFree]
      exact (iff_of_eq (congrArg (fun u ↦ J.paramFormula.Realize u default)
        (funext fun k ↦ show πI _ = wJ k by rw [hz_k k, hzπ k]))).mpr hwJ
    refine ⟨wK, ?_⟩; dsimp only [compParamFormula]
    rw [realize_inf, realize_relabelFree, hwK_W, realize_sup]
    refine ⟨hwI, Or.inr ?_⟩
    rw [realize_inf, realize_inf, realize_not, realize_allEqFormula_iff, realize_listSup]
    exact ⟨⟨hsub, htags⟩, _, List.mem_ofFn.mpr ⟨i₁, rfl⟩, realize_inf.mpr ⟨hi₁, hparJ⟩⟩

end PiecewiseInterpretation

namespace Theory

private lemma comp_validAt_and_body {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    {I : L₁.PiecewiseInterpretation L₂} {J : L₂.PiecewiseInterpretation L₃}
    (h₁ : T₁.PiecewiseInterpretsVia T₂ I) (h₂ : T₂.PiecewiseInterpretsVia T₃ J)
    (M : Type w) [Nonempty M] [L₁.Structure M] [M ⊨ T₁]
    {wK : Fin (I.comp J).paramDim → M} (hwK : (I.comp J).paramFormula.Realize wK default) :
    (I.comp J).ValidAt M wK ∧
      ∀ σ ∈ T₃, ((I.comp J).translateSentenceBody σ).Realize wK default := by
  have hVI : I.ValidIn M := h₁.validIn_of_models M
  have hwI : I.paramFormula.Realize (wK ∘ PiecewiseInterpretation.compParamW I J) default := by
    have hK := hwK
    dsimp only [PiecewiseInterpretation.comp, PiecewiseInterpretation.compParamFormula] at hK
    exact (realize_relabelFree _ _ _).mp (realize_inf.mp hK).1
  let hVA := hVI.validAt hwI
  let Q₁ := I.InterpretedQuotient M (wK ∘ PiecewiseInterpretation.compParamW I J) hVA.equivalence
  let _ : L₂.Structure Q₁ := hVA.quotientStructure
  have _ : Nonempty Q₁ := let ⟨x, hx⟩ := hVA.nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
  have _ : Q₁ ⊨ T₂ := h₁.models_quotient M hVI hwI
  have hI := hVA.interpretsAt_quotient
  obtain ⟨pwJ, uJ, _, hparJ, hbranch⟩ := PiecewiseInterpretation.compParam_extract I J hI hwK
  have hVJ : J.ValidIn Q₁ := h₂.validIn_of_models Q₁
  let hVJA := hVJ.validAt hparJ
  let Q₂ := J.InterpretedQuotient Q₁ (fun k ↦ hVA.proj ⟨pwJ k, uJ k⟩) hVJA.equivalence
  let _ : L₃.Structure Q₂ := hVJA.quotientStructure
  have _ : Nonempty Q₂ := let ⟨x, hx⟩ := hVJA.nonempty; ⟨J.quotientMk _ ⟨x, hx⟩⟩
  have hQ₂ : Q₂ ⊨ T₃ := h₂.models_quotient Q₁ hVJ hparJ
  have hK := PiecewiseInterpretation.comp_interpretsAt I J hI hbranch hVJA.interpretsAt_quotient
  exact ⟨hK.validAt, fun σ hσ ↦
    ((I.comp J).realize_translateSentenceBody_iff hK σ).mpr (hQ₂.realize_of_mem σ hσ)⟩

/-- Composition of piecewise theory interpretations: if `T₁` piecewise-interprets `T₂` via `I`
and `T₂` piecewise-interprets `T₃` via `J`, then `T₁` piecewise-interprets `T₃` via `I.comp J`.
-/
theorem PiecewiseInterpretsVia.comp {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    {I : L₁.PiecewiseInterpretation L₂} {J : L₂.PiecewiseInterpretation L₃}
    (h₁ : T₁.PiecewiseInterpretsVia T₂ I) (h₂ : T₂.PiecewiseInterpretsVia T₃ J) :
    T₁.PiecewiseInterpretsVia T₃ (I.comp J) := by
  refine ⟨fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_⟩
  · have hVI := h₁.validIn_of_models M
    obtain ⟨wI, hwI⟩ := hVI.nonempty_param
    let hVA := hVI.validAt hwI
    let Q₁ := I.InterpretedQuotient M wI hVA.equivalence
    let _ : L₂.Structure Q₁ := hVA.quotientStructure
    have _ : Nonempty Q₁ := let ⟨x, hx⟩ := hVA.nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
    have _ : Q₁ ⊨ T₂ := h₁.models_quotient M hVI hwI
    obtain ⟨wJ, hwJ⟩ := (h₂.validIn_of_models Q₁).nonempty_param
    obtain ⟨wK, hwK⟩ := PiecewiseInterpretation.exists_compParam_of_interprets I J
      hVA.interpretsAt_quotient hwI hwJ
    have hV : (I.comp J).ValidIn M :=
      ⟨⟨wK, hwK⟩, fun wK' hwK' ↦ (comp_validAt_and_body h₁ h₂ M hwK').1⟩
    exact ((I.comp J).models_validityTheory_iff M |>.mpr hV).realize_of_mem σ hσ
  · rw [PiecewiseInterpretation.translateSentence_def,
      PiecewiseInterpretation.realize_forallParam_iff]
    intro wK hwK; exact (comp_validAt_and_body h₁ h₂ M hwK).2 σ hσ

/-- Transitivity of `Theory.PiecewiseInterprets`. -/
theorem PiecewiseInterprets.trans {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    (h₁ : T₁.PiecewiseInterprets T₂) (h₂ : T₂.PiecewiseInterprets T₃) :
    T₁.PiecewiseInterprets T₃ :=
  let ⟨_, hI⟩ := h₁; let ⟨_, hJ⟩ := h₂; ⟨_, hI.comp hJ⟩

end Theory

end PiecewiseComposition

end FirstOrder.Language
