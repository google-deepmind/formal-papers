module

public import PaperLib.ModelTheory.Interpretation.PiecewiseCore
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import TauCeti.ModelTheory.Semantics

/-!
# Piecewise Multi-Dimensional Interpretations: Translation, Bridges, and Theory Interpretability

This module builds on `PaperLib.ModelTheory.Interpretation.PiecewiseCore` to formalize recursive
term-graph and bounded-formula translation (`termFormulaEx`, `tupleFormulaEx`,
`translateFormulaWith`, `translateSentence`), semantic soundness over interpreted structures and
quotients, bridges from one-dimensional `SyntacticInterpretation` (`toPiecewiseInterpretation`),
theory interpretability (`Theory.PiecewiseInterpretsVia`, `Theory.PiecewiseInterprets`) with
satisfiability and finite-model preservation, and nontrivial two-piece varying-dimension witnesses.
(Composition and transitivity of general piecewise interpretations are omitted to keep modules
focused and modular.)

## Main declarations

- `FirstOrder.Language.PiecewiseInterpretation.termFormulaEx`,
  `FirstOrder.Language.PiecewiseInterpretation.tupleFormulaEx`,
  `FirstOrder.Language.PiecewiseInterpretation.translateFormulaWith`,
  `FirstOrder.Language.PiecewiseInterpretation.translateSentence`,
  `FirstOrder.Language.PiecewiseInterpretation.realize_termFormulaEx_iff`,
  `FirstOrder.Language.PiecewiseInterpretation.realize_translateFormulaWith_iff`,
  `FirstOrder.Language.PiecewiseInterpretation.realize_translateSentence_quotient_iff`,
  `FirstOrder.Language.PiecewiseInterpretation.realize_translateSentence_iff`: recursive
  translation and semantic soundness.
- `FirstOrder.Language.SyntacticInterpretation.toPiecewiseInterpretation`,
  `FirstOrder.Language.toPiecewiseInterpretation_interpretsAt_iff`,
  `FirstOrder.Language.toPiecewiseInterpretation_validIn_iff`: equivalence with one-dimensional
  syntactic interpretations.
- `FirstOrder.Language.Theory.PiecewiseInterpretsVia`,
  `FirstOrder.Language.Theory.PiecewiseInterprets`,
  `FirstOrder.Language.Theory.PiecewiseInterpretsVia.models_quotient`,
  `FirstOrder.Language.Theory.PiecewiseInterpretsVia.id`,
  `FirstOrder.Language.Theory.InterpretsVia.piecewise`,
  `FirstOrder.Language.Theory.PiecewiseInterprets.isSatisfiable`,
  `FirstOrder.Language.Theory.PiecewiseInterprets.exists_finite_model`: theory interpretability and
  model-transfer theorems.
- `FirstOrder.Language.twoPieceArithInterp`,
  `FirstOrder.Language.exists_nontrivial_twoPiece_validIn`,
  `FirstOrder.Language.exists_nontrivial_not_validIn_piecewise`,
  `FirstOrder.Language.not_piecewiseInterprets_completeTheory_punit_theoryR`: positive and
  negative non-vacuity witnesses.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language
open BoundedFormula

universe u v u' v' w w'

section PiecewiseExtensions

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

namespace PiecewiseInterpretation

section FormulaTranslation

variable (I : L.PiecewiseInterpretation L')

/-- Existential `L`-formula defining the graph of `t : L'.Term γ` under piece assignment
`pieceOf : γ → Fin I.numPieces` with output in piece `q : Fin I.numPieces`. -/
def termFormulaEx {γ : Type*} (pieceOf : γ → Fin I.numPieces) :
    L'.Term γ → ∀ q : Fin I.numPieces,
      L.BoundedFormula
        (Fin I.paramDim ⊕ ((Σ x : γ, Fin (I.dim (pieceOf x))) ⊕ Fin (I.dim q))) 0
  | .var x, q =>
    I.eqAt Sum.inl (pieceOf x) q (fun j ↦ Sum.inr (Sum.inl ⟨x, j⟩)) (fun j ↦ Sum.inr (Sum.inr j))
  | .func (l := m) f ts, q =>
    listSup ((allPieceTuples I.numPieces m).map fun ps ↦
      existsSigma (fun i ↦ I.dim (ps i))
        (let pw := Sum.inl ∘ Sum.inl
         let pzs := fun i j ↦ Sum.inr ⟨i, j⟩
         let py := Sum.inl ∘ Sum.inr ∘ Sum.inr
         listInf (List.ofFn fun i : Fin m ↦
           I.domAt pw (ps i) (pzs i) ⊓
             relabelFree
               (Sum.elim pw (Sum.elim (fun a ↦ Sum.inl (Sum.inr (Sum.inl a))) (pzs i)))
               (termFormulaEx pieceOf (ts i) (ps i))) ⊓
           I.funAt pw f ps q pzs py))

/-- Equational lemma for `termFormulaEx` at a variable. -/
lemma termFormulaEx_var {γ : Type*} (pieceOf : γ → Fin I.numPieces) (x : γ)
    (q : Fin I.numPieces) :
    I.termFormulaEx pieceOf (.var x) q =
      I.eqAt Sum.inl (pieceOf x) q (fun j ↦ Sum.inr (Sum.inl ⟨x, j⟩))
        (fun j ↦ Sum.inr (Sum.inr j)) := rfl

/-- Equational lemma for `termFormulaEx` at a function symbol. -/
lemma termFormulaEx_func {γ : Type*} (pieceOf : γ → Fin I.numPieces) {m : ℕ}
    (f : L'.Functions m) (ts : Fin m → L'.Term γ) (q : Fin I.numPieces) :
    I.termFormulaEx pieceOf (.func f ts) q =
      listSup ((allPieceTuples I.numPieces m).map fun ps ↦
        existsSigma (fun i ↦ I.dim (ps i))
          (let pw := Sum.inl ∘ Sum.inl
           let pzs := fun i j ↦ Sum.inr ⟨i, j⟩
           let py := Sum.inl ∘ Sum.inr ∘ Sum.inr
           listInf (List.ofFn fun i : Fin m ↦
             I.domAt pw (ps i) (pzs i) ⊓
               relabelFree
                 (Sum.elim pw (Sum.elim (fun a ↦ Sum.inl (Sum.inr (Sum.inl a))) (pzs i)))
                 (I.termFormulaEx pieceOf (ts i) (ps i))) ⊓
             I.funAt pw f ps q pzs py)) := rfl

/-- Existentially evaluates `ts : Fin r → L'.Term γ` into piece-tagged tuples and feeds them into
a family `θ` of target `L`-formulas. -/
def tupleFormulaEx {γ : Type*} (pieceOf : γ → Fin I.numPieces) {r : ℕ} (ts : Fin r → L'.Term γ)
    (θ : ∀ ps : Fin r → Fin I.numPieces,
      L.BoundedFormula (Fin I.paramDim ⊕ (Σ i : Fin r, Fin (I.dim (ps i)))) 0) :
    L.BoundedFormula (Fin I.paramDim ⊕ (Σ x : γ, Fin (I.dim (pieceOf x)))) 0 :=
  listSup ((allPieceTuples I.numPieces r).map fun ps ↦
    existsSigma (fun i ↦ I.dim (ps i))
      (let pw := Sum.inl ∘ Sum.inl
       let pzs := fun i j ↦ Sum.inr ⟨i, j⟩
       listInf (List.ofFn fun i : Fin r ↦
         I.domAt pw (ps i) (pzs i) ⊓
           relabelFree (Sum.elim pw (Sum.elim (fun a ↦ Sum.inl (Sum.inr a)) (pzs i)))
             (I.termFormulaEx pieceOf (ts i) (ps i))) ⊓
         relabelFree (Sum.elim pw (fun a ↦ Sum.inr a)) (θ ps)))

/-- Definitional unfolding of `I.tupleFormulaEx`. -/
lemma tupleFormulaEx_def {γ : Type*} (pieceOf : γ → Fin I.numPieces) {r : ℕ}
    (ts : Fin r → L'.Term γ)
    (θ : ∀ ps : Fin r → Fin I.numPieces,
      L.BoundedFormula (Fin I.paramDim ⊕ (Σ i : Fin r, Fin (I.dim (ps i)))) 0) :
    I.tupleFormulaEx pieceOf ts θ =
      listSup ((allPieceTuples I.numPieces r).map fun ps ↦
        existsSigma (fun i ↦ I.dim (ps i))
          (let pw := Sum.inl ∘ Sum.inl
           let pzs := fun i j ↦ Sum.inr ⟨i, j⟩
           listInf (List.ofFn fun i : Fin r ↦
             I.domAt pw (ps i) (pzs i) ⊓
               relabelFree (Sum.elim pw (Sum.elim (fun a ↦ Sum.inl (Sum.inr a)) (pzs i)))
                 (I.termFormulaEx pieceOf (ts i) (ps i))) ⊓
             relabelFree (Sum.elim pw (fun a ↦ Sum.inr a)) (θ ps))) := rfl

/-- Variable-reindexing map pushing `(α, Fin (k + 1))` piece-tuple coordinates into
`((α, Fin k), Fin (dim q))` coordinates. -/
def snocPieceVar {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces) (pk : Fin k → Fin I.numPieces)
    (q : Fin I.numPieces) :
    (Fin I.paramDim ⊕ ((Σ a : α, Fin (I.dim (pα a))) ⊕
      (Σ i : Fin (k + 1), Fin (I.dim (Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i))))) →
    (Fin I.paramDim ⊕ ((Σ a : α, Fin (I.dim (pα a))) ⊕
      (Σ i : Fin k, Fin (I.dim (pk i))))) ⊕ Fin (I.dim q)
  | .inl w => Sum.inl (Sum.inl w)
  | .inr (.inl a) => Sum.inl (Sum.inr (Sum.inl a))
  | .inr (.inr ⟨i, j⟩) =>
    Fin.lastCases
      (motive := fun i' ↦ Fin (I.dim (Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i')) →
        (Fin I.paramDim ⊕ ((Σ a : α, Fin (I.dim (pα a))) ⊕
          (Σ i : Fin k, Fin (I.dim (pk i))))) ⊕ Fin (I.dim q))
      (fun j' ↦ Sum.inr (Fin.cast
        (congrArg I.dim (Fin.snoc_last (α := fun _ ↦ Fin I.numPieces) q pk)) j'))
      (fun i₀ j' ↦ Sum.inl (Sum.inr (Sum.inr ⟨i₀, Fin.cast
        (congrArg I.dim (Fin.snoc_castSucc (α := fun _ ↦ Fin I.numPieces) q pk i₀)) j'⟩)))
      i j

/-- Equational lemma for `I.snocPieceVar` on bound variables. -/
lemma snocPieceVar_inr_inr {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces)
    (pk : Fin k → Fin I.numPieces) (q : Fin I.numPieces)
    (i : Fin (k + 1)) (j : Fin (I.dim (Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i))) :
    I.snocPieceVar pα pk q (.inr (.inr ⟨i, j⟩)) =
      Fin.lastCases
        (motive := fun i' ↦ Fin (I.dim (Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i')) →
          (Fin I.paramDim ⊕ ((Σ a : α, Fin (I.dim (pα a))) ⊕
            (Σ i : Fin k, Fin (I.dim (pk i))))) ⊕ Fin (I.dim q))
        (fun j' ↦ Sum.inr (Fin.cast
          (congrArg I.dim (Fin.snoc_last (α := fun _ ↦ Fin I.numPieces) q pk)) j'))
        (fun i₀ j' ↦ Sum.inl (Sum.inr (Sum.inr ⟨i₀, Fin.cast
          (congrArg I.dim (Fin.snoc_castSucc (α := fun _ ↦ Fin I.numPieces) q pk i₀)) j'⟩)))
        i j := rfl

/-- Splits a sigma-sum piece-tuple variable context `(Σ x : α ⊕ Fin k, ...)` into free and
bound summands. -/
def splitPieceSum {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces)
    (pk : Fin k → Fin I.numPieces) :
    (Fin I.paramDim ⊕ (Σ x : α ⊕ Fin k, Fin (I.dim (Sum.elim pα pk x)))) →
    Fin I.paramDim ⊕ ((Σ a : α, Fin (I.dim (pα a))) ⊕ (Σ i : Fin k, Fin (I.dim (pk i))))
  | .inl w => .inl w
  | .inr ⟨.inl a, j⟩ => .inr (.inl ⟨a, j⟩)
  | .inr ⟨.inr i, j⟩ => .inr (.inr ⟨i, j⟩)

/-- Recursively translates `φ : L'.BoundedFormula α k` under piece assignments `pα` and `pk` for
free and bound variables. -/
def translateFormulaWith {α : Type*} (pα : α → Fin I.numPieces) :
    ∀ {k : ℕ} (pk : Fin k → Fin I.numPieces), L'.BoundedFormula α k →
      L.BoundedFormula
        (Fin I.paramDim ⊕ ((Σ a : α, Fin (I.dim (pα a))) ⊕ (Σ i : Fin k, Fin (I.dim (pk i))))) 0
  | _, _, .falsum => ⊥
  | _, pk, .equal t₁ t₂ =>
    relabelFree (I.splitPieceSum pα pk)
      (I.tupleFormulaEx (Sum.elim pα pk) (r := 2) (Fin.cases t₁ (fun _ ↦ t₂)) fun ps ↦
        I.eqAt Sum.inl (ps 0) (ps 1) (fun j ↦ Sum.inr ⟨0, j⟩) (fun j ↦ Sum.inr ⟨1, j⟩))
  | _, pk, .rel R ts =>
    relabelFree (I.splitPieceSum pα pk)
      (I.tupleFormulaEx (Sum.elim pα pk) ts fun ps ↦ I.relFormula R ps)
  | _, pk, .imp f₁ f₂ =>
    translateFormulaWith pα pk f₁ ⟹ translateFormulaWith pα pk f₂
  | _, pk, .all f =>
    listInf (List.ofFn fun q : Fin I.numPieces ↦
      forallTuple (I.dim q)
        (I.domAt (Sum.inl ∘ Sum.inl) q Sum.inr ⟹
          relabelFree (I.snocPieceVar pα pk q) (translateFormulaWith pα (Fin.snoc pk q) f)))

/-- Equational lemma for `I.translateFormulaWith` at equality. -/
lemma translateFormulaWith_equal {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces)
    (pk : Fin k → Fin I.numPieces) (t₁ t₂ : L'.Term (α ⊕ Fin k)) :
    I.translateFormulaWith pα pk (.equal t₁ t₂) =
      relabelFree (I.splitPieceSum pα pk)
        (I.tupleFormulaEx (Sum.elim pα pk) (r := 2) (Fin.cases t₁ (fun _ ↦ t₂)) fun ps ↦
          I.eqAt Sum.inl (ps 0) (ps 1) (fun j ↦ Sum.inr ⟨0, j⟩) (fun j ↦ Sum.inr ⟨1, j⟩)) := rfl

/-- Equational lemma for `I.translateFormulaWith` at relation application. -/
lemma translateFormulaWith_rel {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces)
    (pk : Fin k → Fin I.numPieces) {m : ℕ} (R : L'.Relations m)
    (ts : Fin m → L'.Term (α ⊕ Fin k)) :
    I.translateFormulaWith pα pk (.rel R ts) =
      relabelFree (I.splitPieceSum pα pk)
        (I.tupleFormulaEx (Sum.elim pα pk) ts fun ps ↦ I.relFormula R ps) := rfl

/-- Equational lemma for `I.translateFormulaWith` at universal quantification. -/
lemma translateFormulaWith_all {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces)
    (pk : Fin k → Fin I.numPieces) (f : L'.BoundedFormula α (k + 1)) :
    I.translateFormulaWith pα pk (.all f) =
      listInf (List.ofFn fun q : Fin I.numPieces ↦
        forallTuple (I.dim q)
          (I.domAt (Sum.inl ∘ Sum.inl) q Sum.inr ⟹
            relabelFree (I.snocPieceVar pα pk q)
              (I.translateFormulaWith pα (Fin.snoc pk q) f))) := rfl

/-- Parameterized `L`-formula (with free variables `Fin I.paramDim`) translating an
`L'`-sentence `σ`. -/
def translateSentenceBody (σ : L'.Sentence) : L.BoundedFormula (Fin I.paramDim) 0 :=
  relabelFree (Sum.elim _root_.id (Sum.elim (fun a ↦ Empty.elim a.1) (fun i ↦ Fin.elim0 i.1)))
    (I.translateFormulaWith Empty.elim Fin.elim0 σ)

/-- Definitional unfolding of `I.translateSentenceBody σ`. -/
lemma translateSentenceBody_def (σ : L'.Sentence) :
    I.translateSentenceBody σ =
      relabelFree (Sum.elim _root_.id (Sum.elim (fun a ↦ Empty.elim a.1) (fun i ↦ Fin.elim0 i.1)))
        (I.translateFormulaWith Empty.elim Fin.elim0 σ) := rfl

/-- Sentence translation `I.translateSentence σ` quantifying `∀ w, I.paramFormula w → ...`. -/
def translateSentence (σ : L'.Sentence) : L.Sentence :=
  I.forallParam (I.translateSentenceBody σ)

/-- Definitional unfolding of `I.translateSentence σ`. -/
lemma translateSentence_def (σ : L'.Sentence) :
    I.translateSentence σ = I.forallParam (I.translateSentenceBody σ) := rfl

section TranslationSoundness

variable {M : Type w} {N : Type w'} [L.Structure M] [L'.Structure N]

/-- Realization of `I.termFormulaEx pieceOf t q` characterizes `t.realize` under
`hI : I.InterpretsAt M N w π`. -/
theorem realize_termFormulaEx_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) {γ : Type*} (pieceOf : γ → Fin I.numPieces) (t : L'.Term γ)
    (q : Fin I.numPieces) (u : (Σ x : γ, Fin (I.dim (pieceOf x))) → M) (y : Fin (I.dim q) → M)
    (hu : ∀ x : γ, (⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w)
    (hy : (⟨q, y⟩ : I.PieceTuple M) ∈ I.domSet M w) :
    (I.termFormulaEx pieceOf t q).Realize (Sum.elim w (Sum.elim u y)) default ↔
      t.realize (fun x ↦ π ⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩) = π ⟨q, y⟩ := by
  induction t generalizing q y with
  | var x => rw [termFormulaEx, realize_eqAt]; exact hI.eqFormula_iff (hu x) hy
  | @func m f ts ih =>
    rw [termFormulaEx, realize_listSup]; simp only [List.mem_map, Term.realize_func]
    let subAt : ∀ (ps : Fin m → Fin I.numPieces) (zs : (Σ i, Fin (I.dim (ps i))) → M)
        (i : Fin m), Sum.elim (Sum.elim w (Sum.elim u y)) zs ∘
          Sum.elim (Sum.inl ∘ Sum.inl)
            (Sum.elim (fun a ↦ Sum.inl (Sum.inr (Sum.inl a))) fun j ↦ Sum.inr ⟨i, j⟩) =
        Sum.elim w (Sum.elim u fun j ↦ zs ⟨i, j⟩) := fun _ _ _ ↦ by ext (x | (x | x)) <;> rfl
    constructor
    · rintro ⟨_, ⟨ps, _, rfl⟩, h⟩; rw [realize_existsSigma_iff] at h; obtain ⟨zs, hzs'⟩ := h
      simp only [realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, realize_domAt, realize_relabelFree, realize_funAt] at hzs'
      have hzs : ∀ i, (⟨ps i, fun j ↦ zs ⟨i, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w :=
        fun i ↦ (hzs'.1 i).1
      rw [← (hI.funFormula_iff f (fun i ↦ ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩) ⟨q, y⟩ hzs hy).mp hzs'.2]
      congr 1; ext i; exact (ih i (ps i) _ (hzs i)).mp (subAt ps zs i ▸ (hzs'.1 i).2)
    · intro heq
      choose z hzd hzπ using
        fun i : Fin m ↦ hI.surjOn_dom ((ts i).realize fun x ↦ π ⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩)
      let ps : Fin m → Fin I.numPieces := fun i ↦ (z i).1
      let zs : (Σ i : Fin m, Fin (I.dim (ps i))) → M := fun a ↦ (z a.1).2 a.2
      refine ⟨_, ⟨ps, mem_allPieceTuples ps, rfl⟩, (realize_existsSigma_iff _ _ _).mpr ⟨zs, ?_⟩⟩
      simp only [realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, realize_domAt, realize_relabelFree, realize_funAt]
      refine ⟨fun i ↦ ⟨hzd i, subAt ps zs i ▸
        (ih i (ps i) (fun j ↦ zs ⟨i, j⟩) (hzd i)).mpr (hzπ i).symm⟩, ?_⟩
      exact (hI.funFormula_iff f (fun i ↦ ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩) ⟨q, y⟩ hzd hy).mpr
        (by simpa [Function.comp_def, ps, zs, hzπ] using heq)

/-- Realization of `I.tupleFormulaEx pieceOf ts θ` under `hI : I.InterpretsAt M N w π`. -/
theorem realize_tupleFormulaEx_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) {γ : Type*} (pieceOf : γ → Fin I.numPieces) {r : ℕ}
    (ts : Fin r → L'.Term γ)
    (θ : ∀ ps : Fin r → Fin I.numPieces,
      L.BoundedFormula (Fin I.paramDim ⊕ (Σ i : Fin r, Fin (I.dim (ps i)))) 0)
    (P : (Fin r → N) → Prop)
    (hθ : ∀ (ps : Fin r → Fin I.numPieces) (zs : (Σ i : Fin r, Fin (I.dim (ps i))) → M),
      (∀ i, (⟨ps i, fun j ↦ zs ⟨i, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w) →
        ((θ ps).Realize (Sum.elim w zs) default ↔ P (fun i ↦ π ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩)))
    (u : (Σ x : γ, Fin (I.dim (pieceOf x))) → M)
    (hu : ∀ x : γ, (⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w) :
    (I.tupleFormulaEx pieceOf ts θ).Realize (Sum.elim w u) default ↔
      P (fun i ↦ (ts i).realize fun x ↦ π ⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩) := by
  rw [tupleFormulaEx, realize_listSup]; simp only [List.mem_map]
  let subAt : ∀ (ps : Fin r → Fin I.numPieces) (zs : (Σ i, Fin (I.dim (ps i))) → M)
      (i : Fin r), Sum.elim (Sum.elim w u) zs ∘ Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim (fun a ↦ Sum.inl (Sum.inr a)) fun j ↦ Sum.inr ⟨i, j⟩) =
      Sum.elim w (Sum.elim u fun j ↦ zs ⟨i, j⟩) := fun _ _ _ ↦ by ext (x | (x | x)) <;> rfl
  let θAt : ∀ (ps : Fin r → Fin I.numPieces) (zs : (Σ i, Fin (I.dim (ps i))) → M),
      Sum.elim (Sum.elim w u) zs ∘ Sum.elim (Sum.inl ∘ Sum.inl) (fun a ↦ Sum.inr a) =
      Sum.elim w zs := fun _ _ ↦ by ext (x | x) <;> rfl
  constructor
  · rintro ⟨_, ⟨ps, _, rfl⟩, h⟩; rw [realize_existsSigma_iff] at h; obtain ⟨zs, hzs'⟩ := h
    simp only [realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, realize_domAt, realize_relabelFree] at hzs'
    have hzs : ∀ i, (⟨ps i, fun j ↦ zs ⟨i, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w :=
      fun i ↦ (hzs'.1 i).1
    have hts : (fun i ↦ π ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩) =
        fun i ↦ (ts i).realize fun x ↦ π ⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩ := by
      ext i; exact ((I.realize_termFormulaEx_iff hI pieceOf (ts i) (ps i) u _ hu (hzs i)).mp
        (subAt ps zs i ▸ (hzs'.1 i).2)).symm
    rw [← hts]; exact (hθ ps zs hzs).mp (θAt ps zs ▸ hzs'.2)
  · intro hP
    choose z hzd hzπ using
      fun i : Fin r ↦ hI.surjOn_dom ((ts i).realize fun x ↦ π ⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩)
    let ps : Fin r → Fin I.numPieces := fun i ↦ (z i).1
    let zs : (Σ i : Fin r, Fin (I.dim (ps i))) → M := fun a ↦ (z a.1).2 a.2
    refine ⟨_, ⟨ps, mem_allPieceTuples ps, rfl⟩, (realize_existsSigma_iff _ _ _).mpr ⟨zs, ?_⟩⟩
    simp only [realize_inf, realize_listInf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, realize_domAt, realize_relabelFree]
    refine ⟨fun i ↦ ⟨hzd i, subAt ps zs i ▸
      (I.realize_termFormulaEx_iff hI pieceOf (ts i) (ps i) u _ hu (hzd i)).mpr
        (hzπ i).symm⟩, ?_⟩
    have hts : (fun i ↦ π ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩) =
        fun i ↦ (ts i).realize fun x ↦ π ⟨pieceOf x, fun j ↦ u ⟨x, j⟩⟩ := by ext i; exact hzπ i
    exact θAt ps zs ▸ (hθ ps zs hzd).mpr (hts ▸ hP)

omit [L.Structure M] in
private lemma pieceTuple_cast_eq {p₁ p₂ : Fin I.numPieces} (h : p₁ = p₂)
    (f : Fin (I.dim p₂) → M) :
    (⟨p₁, fun j ↦ f (Fin.cast (congrArg I.dim h) j)⟩ : I.PieceTuple M) = ⟨p₂, f⟩ := by
  subst h; rfl

private def mergePieceArgs {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces)
    (pk : Fin k → Fin I.numPieces) (u : (Σ a : α, Fin (I.dim (pα a))) → M)
    (xs : (Σ i : Fin k, Fin (I.dim (pk i))) → M) :
    (Σ x : α ⊕ Fin k, Fin (I.dim (Sum.elim pα pk x))) → M
  | ⟨.inl a, j⟩ => u ⟨a, j⟩
  | ⟨.inr i, j⟩ => xs ⟨i, j⟩

omit [L.Structure M] in
private lemma splitPieceSum_elim {α : Type*} {k : ℕ} (pα : α → Fin I.numPieces)
    (pk : Fin k → Fin I.numPieces) (w : Fin I.paramDim → M)
    (u : (Σ a : α, Fin (I.dim (pα a))) → M) (xs : (Σ i : Fin k, Fin (I.dim (pk i))) → M) :
    Sum.elim w (Sum.elim u xs) ∘ I.splitPieceSum pα pk =
      Sum.elim w (I.mergePieceArgs pα pk u xs) := by
  ext (z | ⟨a | i, j⟩) <;> rfl

private def snocPieceArgs {k : ℕ} (pk : Fin k → Fin I.numPieces) (q : Fin I.numPieces)
    (xs : (Σ i : Fin k, Fin (I.dim (pk i))) → M) (y : Fin (I.dim q) → M) :
    (Σ i : Fin (k + 1), Fin (I.dim (Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i))) → M
  | ⟨i, j⟩ =>
    Fin.lastCases
      (motive := fun i' ↦ Fin (I.dim (Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i')) → M)
      (fun j' ↦ y (Fin.cast
        (congrArg I.dim (Fin.snoc_last (α := fun _ ↦ Fin I.numPieces) q pk)) j'))
      (fun i₀ j' ↦ xs ⟨i₀, Fin.cast
        (congrArg I.dim (Fin.snoc_castSucc (α := fun _ ↦ Fin I.numPieces) q pk i₀)) j'⟩)
      i j

/-- Realization of `I.translateFormulaWith pα pk φ` under `hI : I.InterpretsAt M N w π`. -/
theorem realize_translateFormulaWith_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) {α : Type*} (pα : α → Fin I.numPieces) {k : ℕ}
    (φ : L'.BoundedFormula α k) (pk : Fin k → Fin I.numPieces)
    (u : (Σ a : α, Fin (I.dim (pα a))) → M) (xs : (Σ i : Fin k, Fin (I.dim (pk i))) → M)
    (hu : ∀ a : α, (⟨pα a, fun j ↦ u ⟨a, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w)
    (hxs : ∀ i : Fin k, (⟨pk i, fun j ↦ xs ⟨i, j⟩⟩ : I.PieceTuple M) ∈ I.domSet M w) :
    (I.translateFormulaWith pα pk φ).Realize (Sum.elim w (Sum.elim u xs)) default ↔
      φ.Realize (fun a ↦ π ⟨pα a, fun j ↦ u ⟨a, j⟩⟩)
        (fun i ↦ π ⟨pk i, fun j ↦ xs ⟨i, j⟩⟩) := by
  induction φ with
  | falsum => rfl
  | @equal k t₁ t₂ =>
    have hu' : ∀ x, (⟨Sum.elim pα pk x, fun j ↦ I.mergePieceArgs pα pk u xs ⟨x, j⟩⟩ :
        I.PieceTuple M) ∈ I.domSet M w := fun | .inl a => hu a | .inr i => hxs i
    rw [translateFormulaWith, realize_relabelFree, splitPieceSum_elim]
    rw [I.realize_tupleFormulaEx_iff hI (Sum.elim pα pk) (Fin.cases t₁ (fun _ ↦ t₂))
      (fun ps ↦ I.eqAt Sum.inl (ps 0) (ps 1) (fun j ↦ Sum.inr ⟨0, j⟩) (fun j ↦ Sum.inr ⟨1, j⟩))
      (fun v ↦ v 0 = v 1)
      (fun ps zs hzs ↦ by rw [realize_eqAt]; exact hI.eqFormula_iff (hzs 0) (hzs 1))
      (I.mergePieceArgs pα pk u xs) hu']
    have hval : (fun x : α ⊕ Fin k ↦
          π ⟨Sum.elim pα pk x, fun j ↦ I.mergePieceArgs pα pk u xs ⟨x, j⟩⟩) =
        Sum.elim (fun a ↦ π ⟨pα a, fun j ↦ u ⟨a, j⟩⟩)
          (fun i ↦ π ⟨pk i, fun j ↦ xs ⟨i, j⟩⟩) := by ext (a | i) <;> rfl
    simp only [Realize]; rw [hval]; rfl
  | @rel k r R ts =>
    have hu' : ∀ x, (⟨Sum.elim pα pk x, fun j ↦ I.mergePieceArgs pα pk u xs ⟨x, j⟩⟩ :
        I.PieceTuple M) ∈ I.domSet M w := fun | .inl a => hu a | .inr i => hxs i
    rw [translateFormulaWith, realize_relabelFree, splitPieceSum_elim]
    rw [I.realize_tupleFormulaEx_iff hI (Sum.elim pα pk) ts
      (fun ps ↦ I.relFormula R ps) (Structure.RelMap R)
      (fun ps zs hzs ↦ hI.relFormula_iff R (fun i ↦ ⟨ps i, fun j ↦ zs ⟨i, j⟩⟩) hzs)
      (I.mergePieceArgs pα pk u xs) hu']
    have hval : (fun x : α ⊕ Fin k ↦
          π ⟨Sum.elim pα pk x, fun j ↦ I.mergePieceArgs pα pk u xs ⟨x, j⟩⟩) =
        Sum.elim (fun a ↦ π ⟨pα a, fun j ↦ u ⟨a, j⟩⟩)
          (fun i ↦ π ⟨pk i, fun j ↦ xs ⟨i, j⟩⟩) := by ext (a | i) <;> rfl
    simp only [Realize]; rw [hval]
  | imp f₁ f₂ ih₁ ih₂ =>
    rw [translateFormulaWith, realize_imp, ih₁ pk xs hxs, ih₂ pk xs hxs, realize_imp]
  | @all k f ih =>
    rw [translateFormulaWith, realize_listInf]
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      realize_forallTuple_iff, realize_imp, realize_domAt, realize_relabelFree, realize_all]
    have hstep : ∀ (q : Fin I.numPieces) (y : Fin (I.dim q) → M),
        (⟨q, y⟩ : I.PieceTuple M) ∈ I.domSet M w →
          ((I.translateFormulaWith pα (Fin.snoc pk q) f).Realize
              (Sum.elim (Sum.elim w (Sum.elim u xs)) y ∘ I.snocPieceVar pα pk q) default ↔
            f.Realize (fun a ↦ π ⟨pα a, fun j ↦ u ⟨a, j⟩⟩)
              (Fin.snoc (fun i ↦ π ⟨pk i, fun j ↦ xs ⟨i, j⟩⟩) (π ⟨q, y⟩))) := by
      intro q y hy
      let xs' := I.snocPieceArgs pk q xs y
      have hxs' : ∀ i : Fin (k + 1),
          (⟨Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i, fun j ↦ xs' ⟨i, j⟩⟩ :
            I.PieceTuple M) ∈ I.domSet M w :=
        Fin.lastCases
          (motive := fun i ↦
            (⟨Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i, fun j ↦ xs' ⟨i, j⟩⟩ :
              I.PieceTuple M) ∈ I.domSet M w)
          (by simpa [xs', snocPieceArgs,
            I.pieceTuple_cast_eq (Fin.snoc_last (α := fun _ ↦ Fin I.numPieces) q pk) y] using hy)
          (fun i₀ ↦ by
            simpa [xs', snocPieceArgs, I.pieceTuple_cast_eq
              (Fin.snoc_castSucc (α := fun _ ↦ Fin I.numPieces) q pk i₀) (fun j ↦ xs ⟨i₀, j⟩)]
              using hxs i₀)
      have hcomp : Sum.elim (Sum.elim w (Sum.elim u xs)) y ∘ I.snocPieceVar pα pk q =
          Sum.elim w (Sum.elim u xs') := by
        ext (z | ⟨a, j⟩ | ⟨i, j⟩) <;> try rfl
        induction i using Fin.lastCases <;> simp [snocPieceVar, xs', snocPieceArgs]
      have hsnoc : (fun i ↦ π ⟨Fin.snoc (α := fun _ ↦ Fin I.numPieces) pk q i,
            fun j ↦ xs' ⟨i, j⟩⟩) =
          Fin.snoc (fun i ↦ π ⟨pk i, fun j ↦ xs ⟨i, j⟩⟩) (π ⟨q, y⟩) := by
        ext i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · simp [xs', snocPieceArgs,
            I.pieceTuple_cast_eq (Fin.snoc_last (α := fun _ ↦ Fin I.numPieces) q pk) y]
        · simp [xs', snocPieceArgs, I.pieceTuple_cast_eq
            (Fin.snoc_castSucc (α := fun _ ↦ Fin I.numPieces) q pk i₀) (fun j ↦ xs ⟨i₀, j⟩)]
      rw [hcomp, ih (Fin.snoc pk q) xs' hxs', hsnoc]
    refine ⟨fun hall b ↦ ?_, fun hall q y hy ↦ (hstep q y hy).mpr (hall (π ⟨q, y⟩))⟩
    obtain ⟨⟨q, y⟩, hy, rfl⟩ := hI.surjOn_dom b
    exact (hstep q y hy).mp (hall q y (by simpa [Function.comp_def] using hy))

/-- Realization of `I.translateSentenceBody σ` at an interpreted parameter `w` agrees with
`σ.Realize N`. -/
theorem realize_translateSentenceBody_iff {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hI : I.InterpretsAt M N w π) (σ : L'.Sentence) :
    (I.translateSentenceBody σ).Realize w default ↔ σ.Realize N := by
  rw [translateSentenceBody, realize_relabelFree]
  have h := I.realize_translateFormulaWith_iff hI Empty.elim σ Fin.elim0
    (fun a ↦ Empty.elim a.1) (fun i ↦ Fin.elim0 i.1) (fun a ↦ a.elim) (fun i ↦ i.elim0)
  have hcomp :
      w ∘ Sum.elim _root_.id
          (Sum.elim (fun a : Σ a : Empty, Fin (I.dim (Empty.elim a)) ↦ Empty.elim a.1)
            (fun i : Σ i : Fin 0, Fin (I.dim (Fin.elim0 i)) ↦ Fin.elim0 i.1)) =
        Sum.elim w (Sum.elim (fun a ↦ Empty.elim a.1) (fun i ↦ Fin.elim0 i.1)) := by
    ext (z | ⟨a, _⟩ | ⟨i, _⟩)
    · rfl
    · exact Empty.elim a
    · exact Fin.elim0 i
  rw [hcomp, h, Sentence.Realize, Formula.Realize]
  exact iff_of_eq (congrArg₂ (fun v xs ↦ BoundedFormula.Realize σ v xs)
    (funext fun e ↦ Empty.elim e) (funext fun i ↦ Fin.elim0 i))

/-- Quotient sentence translation soundness under `hV : I.ValidIn M`. -/
theorem realize_translateSentence_quotient_iff (hV : I.ValidIn M) (σ : L'.Sentence) :
    (M ⊨ I.translateSentence σ) ↔
      ∀ w (hw : I.paramFormula.Realize w default),
        @Sentence.Realize L' (I.InterpretedQuotient M w (hV.validAt hw).equivalence)
          (hV.validAt hw).quotientStructure σ := by
  rw [translateSentence_def, realize_forallParam_iff]
  refine forall_congr' fun w ↦ ⟨fun h hw ↦ ?_, fun h hw ↦ ?_⟩
  · let _ : L'.Structure (I.InterpretedQuotient M w (hV.validAt hw).equivalence) :=
      (hV.validAt hw).quotientStructure
    exact (I.realize_translateSentenceBody_iff (hV.validAt hw).interpretsAt_quotient σ).mp (h hw)
  · let _ : L'.Structure (I.InterpretedQuotient M w (hV.validAt hw).equivalence) :=
      (hV.validAt hw).quotientStructure
    exact (I.realize_translateSentenceBody_iff (hV.validAt hw).interpretsAt_quotient σ).mpr (h hw)

/-- Sentence translation soundness when `I` admits a valid parameter and interprets `N` at every
admissible parameter tuple. -/
theorem realize_translateSentence_iff {π : (Fin I.paramDim → M) → I.PieceTuple M → N}
    (hI : ∀ w, I.paramFormula.Realize w default → I.InterpretsAt M N w (π w))
    (hw : ∃ w : Fin I.paramDim → M, I.paramFormula.Realize w default) (σ : L'.Sentence) :
    (M ⊨ I.translateSentence σ) ↔ σ.Realize N := by
  rw [translateSentence_def, realize_forallParam_iff]
  refine ⟨fun h ↦ ?_, fun hN w hw' ↦ (I.realize_translateSentenceBody_iff (hI w hw') σ).mpr hN⟩
  obtain ⟨w₀, hw₀⟩ := hw
  exact (I.realize_translateSentenceBody_iff (hI w₀ hw₀) σ).mp (h w₀ hw₀)

/-- Extracting `σ.Realize N` from `M ⊨ I.translateSentence σ` at an interpreted parameter `w`. -/
theorem realize_of_realize_translateSentence {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (σ : L'.Sentence) (hM : M ⊨ I.translateSentence σ)
    (hw : I.paramFormula.Realize w default) (hI : I.InterpretsAt M N w π) : σ.Realize N := by
  rw [translateSentence_def, realize_forallParam_iff] at hM
  exact (I.realize_translateSentenceBody_iff hI σ).mp (hM w hw)

/-- Parameter-free sentence translation soundness (`I.paramDim = 0`). -/
theorem realize_translateSentence_iff_of_paramDim_zero (hdim : I.paramDim = 0)
    {w : Fin I.paramDim → M} {π : I.PieceTuple M → N}
    (hw : I.paramFormula.Realize w default) (hI : I.InterpretsAt M N w π) (σ : L'.Sentence) :
    (M ⊨ I.translateSentence σ) ↔ σ.Realize N := by
  have hsub : Subsingleton (Fin I.paramDim → M) := by rw [hdim]; exact inferInstance
  exact I.realize_translateSentence_iff (fun w' _ ↦ Subsingleton.elim w' w ▸ hI) ⟨w, hw⟩ σ

end TranslationSoundness

end FormulaTranslation

end PiecewiseInterpretation

section OneDimBridgeAndTheory

/-- Converts a `1`-dimensional parameter-free `L.SyntacticInterpretation L'` into a `1`-piece,
`1`-dimensional, parameter-free `L.PiecewiseInterpretation L'`. -/
def SyntacticInterpretation.toPiecewiseInterpretation (I : L.SyntacticInterpretation L') :
    L.PiecewiseInterpretation L' where
  numPieces := 1
  dim _ := 1
  paramDim := 0
  paramFormula := ⊤
  domFormula _ := relabelFree Sum.inr I.domFormula
  eqFormula _ _ :=
    relabelFree (Fin.cases (Sum.inr (Sum.inl 0)) fun _ ↦ Sum.inr (Sum.inr 0)) I.eqFormula
  funFormula f _ _ := relabelFree
    (fun | .inl i => Sum.inr (Sum.inl ⟨i, 0⟩) | .inr _ => Sum.inr (Sum.inr 0))
    (I.funFormula f)
  relFormula R _ := relabelFree (fun i ↦ Sum.inr ⟨i, 0⟩) (I.relFormula R)

/-- Number of pieces of `I.toPiecewiseInterpretation` is `1`. -/
@[simp, grind =] lemma SyntacticInterpretation.toPiecewiseInterpretation_numPieces
    (I : L.SyntacticInterpretation L') : I.toPiecewiseInterpretation.numPieces = 1 := rfl

/-- Every piece of `I.toPiecewiseInterpretation` has dimension `1`. -/
@[simp, grind =] lemma SyntacticInterpretation.toPiecewiseInterpretation_dim
    (I : L.SyntacticInterpretation L') (p : Fin I.toPiecewiseInterpretation.numPieces) :
    I.toPiecewiseInterpretation.dim p = 1 := rfl

/-- Parameter dimension of `I.toPiecewiseInterpretation` is `0`. -/
@[simp, grind =] lemma SyntacticInterpretation.toPiecewiseInterpretation_paramDim
    (I : L.SyntacticInterpretation L') : I.toPiecewiseInterpretation.paramDim = 0 := rfl

/-- Parameter formula of `I.toPiecewiseInterpretation` is `⊤`. -/
@[simp, grind =] lemma SyntacticInterpretation.toPiecewiseInterpretation_paramFormula
    (I : L.SyntacticInterpretation L') : I.toPiecewiseInterpretation.paramFormula = ⊤ := rfl

section BridgeLemmas

variable {I : L.SyntacticInterpretation L'} {M : Type w} {N : Type w'}
  [L.Structure M] [L'.Structure N]

/-- Membership in `I.toPiecewiseInterpretation.domSet M w` reduces to `I.domSet M`. -/
@[grind =]
lemma toPiecewiseInterpretation_domSet_iff (w : Fin I.toPiecewiseInterpretation.paramDim → M)
    (x : I.toPiecewiseInterpretation.PieceTuple M) :
    x ∈ I.toPiecewiseInterpretation.domSet M w ↔ x.2 ⟨0, by simp⟩ ∈ I.domSet M := by
  rw [PiecewiseInterpretation.mem_domSet_iff, SyntacticInterpretation.mem_domSet_iff]
  dsimp [SyntacticInterpretation.toPiecewiseInterpretation]
  rw [realize_relabelFree]
  exact iff_of_eq (congrArg (fun u ↦ I.domFormula.Realize u default) (by ext i; fin_cases i; rfl))

omit [L.Structure M] in
private lemma toPiecewiseInterpretation_tuple_eq (I : L.SyntacticInterpretation L')
    (x : I.toPiecewiseInterpretation.PieceTuple M) :
    x = ⟨⟨0, by simp⟩, fun _ ↦ x.2 ⟨0, by simp⟩⟩ := by
  have : Subsingleton (Fin I.toPiecewiseInterpretation.numPieces) := by
    rw [SyntacticInterpretation.toPiecewiseInterpretation_numPieces]; infer_instance
  rcases x with ⟨p, f⟩
  have hp : p = ⟨0, by simp⟩ := Subsingleton.elim p _
  subst hp; congr 1; ext i; fin_cases i; rfl

/-- `I.toPiecewiseInterpretation` interprets `N` in `M` along `π'` iff `I` interprets `N` in `M`
along `fun a ↦ π' ⟨⟨0, by simp⟩, fun _ ↦ a⟩`. -/
theorem toPiecewiseInterpretation_interpretsAt_iff
    (w : Fin I.toPiecewiseInterpretation.paramDim → M)
    (π' : I.toPiecewiseInterpretation.PieceTuple M → N) :
    I.toPiecewiseInterpretation.InterpretsAt M N w π' ↔
      I.Interprets M N (fun a ↦ π' ⟨⟨0, by simp⟩, fun _ ↦ a⟩) := by
  have : Subsingleton (Fin I.toPiecewiseInterpretation.numPieces) := by
    rw [SyntacticInterpretation.toPiecewiseInterpretation_numPieces]; infer_instance
  let p₀ : Fin I.toPiecewiseInterpretation.numPieces := ⟨0, by simp⟩
  let z₀ : ∀ p, Fin (I.toPiecewiseInterpretation.dim p) := fun _ ↦ ⟨0, by simp⟩
  let π : M → N := fun a ↦ π' ⟨p₀, fun _ ↦ a⟩
  have hπ : ∀ x : I.toPiecewiseInterpretation.PieceTuple M, π' x = π (x.2 (z₀ x.1)) := fun x ↦ by
    rw [toPiecewiseInterpretation_tuple_eq I x]
  have heq_f : ∀ (a₁ a₂ : I.toPiecewiseInterpretation.PieceTuple M),
      (I.toPiecewiseInterpretation.eqFormula a₁.1 a₂.1).Realize
          (Sum.elim w (Sum.elim a₁.2 a₂.2)) default ↔
        I.eqFormula.Realize (Fin.cases (a₁.2 (z₀ a₁.1)) fun _ ↦ a₂.2 (z₀ a₂.1)) default :=
    fun a₁ a₂ ↦ by
      dsimp [SyntacticInterpretation.toPiecewiseInterpretation]; rw [realize_relabelFree]
      exact iff_of_eq (congrArg (fun u ↦ I.eqFormula.Realize u default)
        (by ext i; fin_cases i <;> rfl))
  have hfun_f : ∀ {m} (f : L'.Functions m) (zs : Fin m → I.toPiecewiseInterpretation.PieceTuple M)
      (y : I.toPiecewiseInterpretation.PieceTuple M),
      (I.toPiecewiseInterpretation.funFormula f (fun i ↦ (zs i).1) y.1).Realize
          (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default ↔
        (I.funFormula f).Realize
          (Sum.elim (fun i ↦ (zs i).2 (z₀ (zs i).1)) fun _ ↦ y.2 (z₀ y.1)) default := by
    intro m f zs y
    rcases y with ⟨yq, yf⟩; have hyq : yq = p₀ := Subsingleton.elim yq p₀; subst hyq
    dsimp [SyntacticInterpretation.toPiecewiseInterpretation, p₀, z₀]
    rw [realize_relabelFree]
    refine iff_of_eq (congrArg (fun u ↦ (I.funFormula f).Realize u default) ?_)
    ext (i | i)
    · rfl
    · fin_cases i; rfl
  have hrel_f : ∀ {m} (R : L'.Relations m) (zs : Fin m → I.toPiecewiseInterpretation.PieceTuple M),
      (I.toPiecewiseInterpretation.relFormula R (fun i ↦ (zs i).1)).Realize
          (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default ↔
        (I.relFormula R).Realize (fun i ↦ (zs i).2 (z₀ (zs i).1)) default := fun R zs ↦ by
    dsimp [SyntacticInterpretation.toPiecewiseInterpretation, z₀]; rw [realize_relabelFree]
    exact iff_of_eq (congrArg (fun u ↦ (I.relFormula R).Realize u default) (by ext i; rfl))
  rw [PiecewiseInterpretation.interpretsAt_iff, SyntacticInterpretation.interprets_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun b ↦ ?_, fun ha₁ ha₂ ↦ ?_, fun f zs y hzs hy ↦ ?_,
      fun R zs hzs ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun b ↦ ?_, fun ha₁ ha₂ ↦ ?_, fun f zs y hzs hy ↦ ?_,
      fun R zs hzs ↦ ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := h1 b
    exact ⟨a.2 (z₀ a.1), (toPiecewiseInterpretation_domSet_iff w a).mp ha, (hπ a).symm⟩
  · have h := h2 ((toPiecewiseInterpretation_domSet_iff w ⟨p₀, fun _ ↦ _⟩).mpr ha₁)
      ((toPiecewiseInterpretation_domSet_iff w ⟨p₀, fun _ ↦ _⟩).mpr ha₂)
    rwa [heq_f] at h
  · have h := h3 f (fun i ↦ ⟨p₀, fun _ ↦ zs i⟩) ⟨p₀, fun _ ↦ y⟩
      (fun i ↦ (toPiecewiseInterpretation_domSet_iff w _).mpr (hzs i))
      ((toPiecewiseInterpretation_domSet_iff w _).mpr hy)
    rwa [hfun_f] at h
  · have h := h4 R (fun i ↦ ⟨p₀, fun _ ↦ zs i⟩)
      (fun i ↦ (toPiecewiseInterpretation_domSet_iff w _).mpr (hzs i))
    rwa [hrel_f] at h
  · obtain ⟨a, ha, rfl⟩ := h1 b
    exact ⟨⟨p₀, fun _ ↦ a⟩, (toPiecewiseInterpretation_domSet_iff w _).mpr ha, rfl⟩
  · rw [heq_f, hπ, hπ]
    exact h2 ((toPiecewiseInterpretation_domSet_iff w _).mp ha₁)
      ((toPiecewiseInterpretation_domSet_iff w _).mp ha₂)
  · rw [hfun_f, show π' ∘ zs = π ∘ fun i ↦ (zs i).2 (z₀ (zs i).1) from
      funext fun i ↦ hπ (zs i), hπ]
    exact h3 f _ _ (fun i ↦ (toPiecewiseInterpretation_domSet_iff w _).mp (hzs i))
      ((toPiecewiseInterpretation_domSet_iff w _).mp hy)
  · rw [hrel_f, show π' ∘ zs = π ∘ fun i ↦ (zs i).2 (z₀ (zs i).1) from
      funext fun i ↦ hπ (zs i)]
    exact h4 R _ (fun i ↦ (toPiecewiseInterpretation_domSet_iff w _).mp (hzs i))

/-- Lifting `SyntacticInterpretation.Interprets` to `toPiecewiseInterpretation.InterpretsAt`. -/
theorem SyntacticInterpretation.Interprets.interpretsAt {π : M → N}
    (hI : I.Interprets M N π) (w : Fin I.toPiecewiseInterpretation.paramDim → M) :
    I.toPiecewiseInterpretation.InterpretsAt M N w (fun x ↦ π (x.2 ⟨0, by simp⟩)) :=
  (toPiecewiseInterpretation_interpretsAt_iff w (fun x ↦ π (x.2 ⟨0, by simp⟩))).mpr hI

/-- Pointwise validity of `I.toPiecewiseInterpretation` in `M` is equivalent to `I.ValidIn M`. -/
theorem toPiecewiseInterpretation_validAt_iff
    (w : Fin I.toPiecewiseInterpretation.paramDim → M) :
    I.toPiecewiseInterpretation.ValidAt M w ↔ I.ValidIn M := by
  refine ⟨fun hV ↦ ?_, fun hV ↦ ?_⟩
  · let _ : L'.Structure (I.toPiecewiseInterpretation.InterpretedQuotient M w hV.equivalence) :=
      hV.quotientStructure
    have _ : Nonempty (I.toPiecewiseInterpretation.InterpretedQuotient M w hV.equivalence) :=
      let ⟨x, hx⟩ := hV.nonempty; ⟨I.toPiecewiseInterpretation.quotientMk _ ⟨x, hx⟩⟩
    exact ((toPiecewiseInterpretation_interpretsAt_iff w _).mp hV.interpretsAt_quotient).validIn
  · let _ : L'.Structure (I.InterpretedQuotient M hV.equivalence) := hV.quotientStructure
    have _ : Nonempty (I.InterpretedQuotient M hV.equivalence) :=
      let ⟨x, hx⟩ := hV.nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
    exact (hV.interprets_quotient.interpretsAt w).validAt

/-- Overall validity of `I.toPiecewiseInterpretation` in `M` is equivalent to `I.ValidIn M`. -/
theorem toPiecewiseInterpretation_validIn_iff :
    I.toPiecewiseInterpretation.ValidIn M ↔ I.ValidIn M := by
  rw [PiecewiseInterpretation.validIn_iff]
  refine ⟨fun ⟨⟨w, _⟩, hall⟩ ↦
      (toPiecewiseInterpretation_validAt_iff w).mp
        (hall w (by rw [SyntacticInterpretation.toPiecewiseInterpretation_paramFormula,
          BoundedFormula.realize_top]; trivial)),
    fun hV ↦ ⟨⟨fun k ↦ Fin.elim0 (Fin.cast (by simp) k), by
        rw [SyntacticInterpretation.toPiecewiseInterpretation_paramFormula,
          BoundedFormula.realize_top]; trivial⟩,
      fun w _ ↦ (toPiecewiseInterpretation_validAt_iff w).mpr hV⟩⟩

end BridgeLemmas

namespace Theory

/-- `T` piecewise-interprets `S` via `I : L.PiecewiseInterpretation L'` if `T` entails every
axiom of `I.validityTheory` and the `I`-translation of every sentence in `S`. -/
def PiecewiseInterpretsVia (T : L.Theory) (S : L'.Theory)
    (I : L.PiecewiseInterpretation L') : Prop :=
  (∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) ∧ (∀ σ ∈ S, T ⊨ᵇ I.translateSentence σ)

/-- Definitional unfolding of `T.PiecewiseInterpretsVia S I`. -/
lemma piecewiseInterpretsVia_def (T : L.Theory) (S : L'.Theory)
    (I : L.PiecewiseInterpretation L') :
    T.PiecewiseInterpretsVia S I =
      ((∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) ∧ (∀ σ ∈ S, T ⊨ᵇ I.translateSentence σ)) := rfl

/-- Characterization of `T.PiecewiseInterpretsVia S I`. -/
@[grind =]
lemma piecewiseInterpretsVia_iff (T : L.Theory) (S : L'.Theory)
    (I : L.PiecewiseInterpretation L') :
    T.PiecewiseInterpretsVia S I ↔
      (∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) ∧ (∀ σ ∈ S, T ⊨ᵇ I.translateSentence σ) := Iff.rfl

/-- `T` piecewise-interprets `S` if there exists `I : L.PiecewiseInterpretation L'` such that
`T.PiecewiseInterpretsVia S I`. -/
def PiecewiseInterprets (T : L.Theory) (S : L'.Theory) : Prop :=
  ∃ I : L.PiecewiseInterpretation L', T.PiecewiseInterpretsVia S I

/-- Definitional unfolding of `T.PiecewiseInterprets S`. -/
lemma piecewiseInterprets_def (T : L.Theory) (S : L'.Theory) :
    T.PiecewiseInterprets S =
      (∃ I : L.PiecewiseInterpretation L', T.PiecewiseInterpretsVia S I) := rfl

/-- Characterization of `T.PiecewiseInterprets S`. -/
@[grind =]
lemma piecewiseInterprets_iff (T : L.Theory) (S : L'.Theory) :
    T.PiecewiseInterprets S ↔
      ∃ I : L.PiecewiseInterpretation L', T.PiecewiseInterpretsVia S I := Iff.rfl

/-- If `T.PiecewiseInterpretsVia S I`, then `I.ValidIn M` holds in every nonempty `M ⊨ T`. -/
theorem PiecewiseInterpretsVia.validIn_of_models {T : L.Theory} {S : L'.Theory}
    {I : L.PiecewiseInterpretation L'} (h : T.PiecewiseInterpretsVia S I)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] : I.ValidIn M :=
  (I.models_validityTheory_iff M).mp <|
    (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (h.1 σ hσ).realize_sentence M

/-- If `T.PiecewiseInterpretsVia S I`, then for every admissible parameter `w` in a nonempty
`M ⊨ T`, the interpreted quotient models `S`. -/
theorem PiecewiseInterpretsVia.models_quotient {T : L.Theory} {S : L'.Theory}
    {I : L.PiecewiseInterpretation L'} (h : T.PiecewiseInterpretsVia S I)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] (hV : I.ValidIn M)
    {w : Fin I.paramDim → M} (hw : I.paramFormula.Realize w default) :
    @Theory.Model L' (I.InterpretedQuotient M w (hV.validAt hw).equivalence)
      (hV.validAt hw).quotientStructure S := by
  let _ : L'.Structure (I.InterpretedQuotient M w (hV.validAt hw).equivalence) :=
    (hV.validAt hw).quotientStructure
  exact (Theory.model_iff S).mpr fun σ hσ ↦
    ((I.realize_translateSentence_quotient_iff hV σ).mp ((h.2 σ hσ).realize_sentence M)) w hw

/-- Left transfer of `PiecewiseInterpretsVia` along semantic entailment. -/
theorem PiecewiseInterpretsVia.of_entails {T₁ T₂ : L.Theory} {S : L'.Theory}
    {I : L.PiecewiseInterpretation L'} (h : T₁.PiecewiseInterpretsVia S I)
    (hent : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) : T₂.PiecewiseInterpretsVia S I :=
  ⟨fun σ hσ ↦ models_of_models_theory hent (h.1 σ hσ),
   fun σ hσ ↦ models_of_models_theory hent (h.2 σ hσ)⟩

/-- Left monotonicity of `PiecewiseInterpretsVia` under theory inclusion. -/
theorem PiecewiseInterpretsVia.mono_left {T₁ T₂ : L.Theory} {S : L'.Theory}
    {I : L.PiecewiseInterpretation L'} (h : T₁.PiecewiseInterpretsVia S I)
    (hsub : T₁ ⊆ T₂) : T₂.PiecewiseInterpretsVia S I :=
  h.of_entails fun _ hτ ↦ models_sentence_of_mem (hsub hτ)

/-- Right monotonicity of `PiecewiseInterpretsVia` under theory inclusion. -/
theorem PiecewiseInterpretsVia.mono_right {T : L.Theory} {S₁ S₂ : L'.Theory}
    {I : L.PiecewiseInterpretation L'} (h : T.PiecewiseInterpretsVia S₂ I)
    (hsub : S₁ ⊆ S₂) : T.PiecewiseInterpretsVia S₁ I := ⟨h.1, fun σ hσ ↦ h.2 σ (hsub hσ)⟩

/-- Left monotonicity of `PiecewiseInterprets` under theory inclusion. -/
theorem PiecewiseInterprets.mono_left {T₁ T₂ : L.Theory} {S : L'.Theory}
    (h : T₁.PiecewiseInterprets S) (hsub : T₁ ⊆ T₂) : T₂.PiecewiseInterprets S :=
  let ⟨I, hI⟩ := h; ⟨I, hI.mono_left hsub⟩

/-- Right monotonicity of `PiecewiseInterprets` under theory inclusion. -/
theorem PiecewiseInterprets.mono_right {T : L.Theory} {S₁ S₂ : L'.Theory}
    (h : T.PiecewiseInterprets S₂) (hsub : S₁ ⊆ S₂) : T.PiecewiseInterprets S₁ :=
  let ⟨I, hI⟩ := h; ⟨I, hI.mono_right hsub⟩

/-- Left transfer of `PiecewiseInterprets` along semantic entailment. -/
theorem PiecewiseInterprets.of_entails {T₁ T₂ : L.Theory} {S : L'.Theory}
    (h : T₁.PiecewiseInterprets S) (hent : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) : T₂.PiecewiseInterprets S :=
  let ⟨I, hI⟩ := h; ⟨I, hI.of_entails hent⟩

/-- Every theory piecewise-interprets itself via `PiecewiseInterpretation.id L`. -/
theorem PiecewiseInterpretsVia.id (T : L.Theory) :
    T.PiecewiseInterpretsVia T (PiecewiseInterpretation.id L) := by
  refine ⟨fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_⟩
  · have hV : (PiecewiseInterpretation.id L).ValidIn M :=
      ⟨⟨fun k ↦ Fin.elim0 (Fin.cast (PiecewiseInterpretation.id_paramDim (L := L)) k), by
          rw [PiecewiseInterpretation.id_paramFormula, BoundedFormula.realize_top]; trivial⟩,
        fun w _ ↦ by
          have hsub : Subsingleton (Fin (PiecewiseInterpretation.id L).paramDim → M) := by
            rw [PiecewiseInterpretation.id_paramDim]; infer_instance
          exact hsub.elim w _ ▸ (PiecewiseInterpretation.id_interpretsAt M).validAt⟩
    exact ((PiecewiseInterpretation.id L).models_validityTheory_iff M |>.mpr hV).realize_of_mem
      σ hσ
  · exact ((PiecewiseInterpretation.id L).realize_translateSentence_iff_of_paramDim_zero rfl
      (by rw [PiecewiseInterpretation.id_paramFormula, BoundedFormula.realize_top]; trivial)
      (PiecewiseInterpretation.id_interpretsAt M) σ).mpr (realize_sentence_of_mem T hσ)

/-- Reflexivity of `Theory.PiecewiseInterprets`. -/
theorem PiecewiseInterprets.refl (T : L.Theory) : T.PiecewiseInterprets T :=
  ⟨_, PiecewiseInterpretsVia.id T⟩

/-- Every `1`-dimensional interpretation `T.InterpretsVia S I` induces a piecewise interpretation
via `I.toPiecewiseInterpretation`. -/
theorem InterpretsVia.piecewise {T : L.Theory} {S : L'.Theory}
    {I : L.SyntacticInterpretation L'} (h : T.InterpretsVia S I) :
    T.PiecewiseInterpretsVia S I.toPiecewiseInterpretation := by
  refine ⟨fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_⟩
  · have hV := (toPiecewiseInterpretation_validIn_iff (I := I) (M := M)).mpr (h.validIn_of_models M)
    exact ((I.toPiecewiseInterpretation.models_validityTheory_iff M).mpr hV).realize_of_mem σ hσ
  · have hV := h.validIn_of_models M
    let Q := I.InterpretedQuotient M hV.equivalence
    let _ : L'.Structure Q := hV.quotientStructure
    let w₀ : Fin I.toPiecewiseInterpretation.paramDim → M :=
      fun k ↦ Fin.elim0 (Fin.cast (by simp) k)
    have hI : I.toPiecewiseInterpretation.InterpretsAt M Q w₀
        (fun x ↦ hV.proj (x.2 ⟨0, by simp⟩)) := hV.interprets_quotient.interpretsAt w₀
    rw [I.toPiecewiseInterpretation.realize_translateSentence_iff_of_paramDim_zero rfl
      (by rw [SyntacticInterpretation.toPiecewiseInterpretation_paramFormula,
        BoundedFormula.realize_top]; trivial) hI σ]
    exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mp
      ((h.2 σ hσ).realize_sentence M)

/-- Every `1`-dimensional theory interpretation lifts to a piecewise theory interpretation. -/
theorem Interprets.piecewise {T : L.Theory} {S : L'.Theory} (h : T.Interprets S) :
    T.PiecewiseInterprets S :=
  let ⟨I, hI⟩ := h; ⟨I.toPiecewiseInterpretation, hI.piecewise⟩

/-- Piecewise interpretability preserves satisfiability of theories. -/
theorem PiecewiseInterprets.isSatisfiable {T : L.Theory} {S : L'.Theory}
    (h : T.PiecewiseInterprets S) (hT : T.IsSatisfiable) : S.IsSatisfiable := by
  obtain ⟨I, hI⟩ := h; obtain ⟨M⟩ := hT
  have hV := hI.validIn_of_models M; obtain ⟨w, hw⟩ := hV.nonempty_param
  let Q := I.InterpretedQuotient M w (hV.validAt hw).equivalence
  let _ : L'.Structure Q := (hV.validAt hw).quotientStructure
  have _ : Nonempty Q := let ⟨x, hx⟩ := (hV.validAt hw).nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
  have _ : Q ⊨ S := hI.models_quotient M hV hw
  exact Theory.Model.isSatisfiable Q

/-- Piecewise interpretability preserves existence of finite nonempty models. -/
theorem PiecewiseInterprets.exists_finite_model {T : L.Theory} {S : L'.Theory}
    (h : T.PiecewiseInterprets S)
    (hfin : ∃ (M : Type w) (_ : Nonempty M) (_ : Finite M) (_ : L.Structure M), M ⊨ T) :
    ∃ (N : Type w) (_ : Nonempty N) (_ : Finite N) (_ : L'.Structure N), N ⊨ S := by
  obtain ⟨M, _, _, _, _⟩ := hfin; obtain ⟨I, hI⟩ := h
  have hV := hI.validIn_of_models M; obtain ⟨w, hw⟩ := hV.nonempty_param
  let Q := I.InterpretedQuotient M w (hV.validAt hw).equivalence
  let _ : L'.Structure Q := (hV.validAt hw).quotientStructure
  have _ : Nonempty Q := let ⟨x, hx⟩ := (hV.validAt hw).nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
  have _ : Finite Q := Quotient.finite _
  exact ⟨Q, ‹_›, ‹_›, ‹_›, hI.models_quotient M hV hw⟩

end Theory

end OneDimBridgeAndTheory

section NonVacuityWitnesses

/-- Piece-dependent dimension function `(0 ↦ 1, 1 ↦ 2)` for `twoPieceArithInterp`. -/
abbrev twoPieceDim (p : Fin 2) : ℕ := if p.val = 0 then 1 else 2

/-- Piece evaluation term for `twoPieceArithInterp` in free context `γ ⊕ Fin 0`. -/
def arithPieceTerm {γ : Type*} (pw : Fin 1 → γ) :
    ∀ p : Fin 2, (Fin (twoPieceDim p) → γ) → Language.arithmetic.Term (γ ⊕ Fin 0)
  | ⟨0, _⟩, px => Term.var (Sum.inl (pw 0)) + Term.var (Sum.inl (px 0))
  | ⟨1, _⟩, px => Term.var (Sum.inl (px 0)) + Term.var (Sum.inl (px 1))

/-- Explicit `2`-piece, piece-varying-dimensional (`twoPieceDim`), parameterized (`paramDim = 1`),
non-identity-preserving interpretation of `Language.arithmetic` in itself. -/
abbrev twoPieceArithInterp : Language.arithmetic.PiecewiseInterpretation Language.arithmetic where
  numPieces := 2
  dim := twoPieceDim
  paramDim := 1
  paramFormula := ⊤
  domFormula _ := ⊤
  eqFormula p q :=
    arithPieceTerm Sum.inl p (Sum.inr ∘ Sum.inl) =' arithPieceTerm Sum.inl q (Sum.inr ∘ Sum.inr)
  funFormula f ps q :=
    Term.func f (fun i ↦ arithPieceTerm Sum.inl (ps i) fun j ↦ Sum.inr (Sum.inl ⟨i, j⟩)) ='
      arithPieceTerm Sum.inl q (Sum.inr ∘ Sum.inr)
  relFormula R ps :=
    Relations.boundedFormula R (fun i ↦ arithPieceTerm Sum.inl (ps i) fun j ↦ Sum.inr ⟨i, j⟩)

/-- Projection map `π : twoPieceArithInterp.PieceTuple ℕ → ℕ` at parameter `w : Fin 1 → ℕ`. -/
def twoPieceArithProj (w : Fin 1 → ℕ) : twoPieceArithInterp.PieceTuple ℕ → ℕ
  | ⟨⟨0, _⟩, x⟩ => w 0 + x 0
  | ⟨⟨1, _⟩, x⟩ => x 0 + x 1

private lemma realize_arithPieceTerm {γ : Type*} (pw : Fin 1 → γ) (p : Fin 2)
    (px : Fin (twoPieceDim p) → γ) (v : γ → ℕ) (xs : Fin 0 → ℕ) :
    Term.realize (Sum.elim v xs) (arithPieceTerm pw p px) =
      twoPieceArithProj (v ∘ pw) ⟨p, fun j ↦ v (px j)⟩ := by
  rcases p with ⟨_ | n, hp⟩
  · change Term.realize (Sum.elim v xs)
      (Term.var (Sum.inl (pw 0)) + Term.var (Sum.inl (px 0))) = _
    rw [FirstOrder.Arithmetic.realize_add]; rfl
  · rcases n with _ | n
    · change Term.realize (Sum.elim v xs)
        (Term.var (Sum.inl (px 0)) + Term.var (Sum.inl (px 1))) = _
      rw [FirstOrder.Arithmetic.realize_add]; rfl
    · omega

/-- At every parameter `w : Fin 1 → ℕ`, `twoPieceArithInterp` interprets `ℕ` in `ℕ` along
`twoPieceArithProj w`. -/
theorem twoPieceArithInterp_interpretsAt (w : Fin 1 → ℕ) :
    twoPieceArithInterp.InterpretsAt ℕ ℕ w (twoPieceArithProj w) := by
  refine ⟨fun b ↦ ⟨⟨1, ![0, b]⟩,
      by rw [PiecewiseInterpretation.mem_domSet_iff]; dsimp [twoPieceArithInterp]
         rw [BoundedFormula.realize_top]; trivial, Nat.zero_add b⟩,
    fun {a₁ a₂} _ _ ↦ ?_, fun f zs y _ _ ↦ ?_, fun R zs _ ↦ ?_⟩
  · dsimp only [twoPieceArithInterp]
    rw [realize_bdEqual, realize_arithPieceTerm, realize_arithPieceTerm]; rfl
  · dsimp only [twoPieceArithInterp]
    rw [realize_bdEqual, Term.realize_func]; simp_rw [realize_arithPieceTerm]; rfl
  · dsimp only [twoPieceArithInterp]
    rw [realize_rel]; simp_rw [realize_arithPieceTerm]; rfl

/-- Positive non-vacuity witness: a genuine `2`-piece, varying-dimension (`1` and `2`),
parameterized (`paramDim = 1`), non-identity-preserving `PiecewiseInterpretation` valid on `ℕ`
identifying distinct representatives across pieces. -/
theorem exists_nontrivial_twoPiece_validIn :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.arithmetic.Structure M)
      (I : Language.arithmetic.PiecewiseInterpretation Language.arithmetic),
      I.numPieces = 2 ∧
      (∃ p q : Fin I.numPieces, I.dim p = 1 ∧ I.dim q = 2 ∧
        ∃ (w : Fin I.paramDim → M) (x y : I.InterpretedDomain M w),
          x.val.1 = p ∧ y.val.1 = q ∧ I.EquivRel M w x y) ∧
      I.paramDim = 1 ∧ I.ValidIn M := by
  refine ⟨ℕ, inferInstance, inferInstance, twoPieceArithInterp, rfl,
    ⟨0, 1, rfl, rfl, 0,
      ⟨⟨0, ![0]⟩, by rw [PiecewiseInterpretation.mem_domSet_iff]; dsimp
                     rw [BoundedFormula.realize_top]; trivial⟩,
      ⟨⟨1, ![0, 0]⟩, by rw [PiecewiseInterpretation.mem_domSet_iff]; dsimp
                        rw [BoundedFormula.realize_top]; trivial⟩,
      rfl, rfl, ?_⟩,
    rfl, ⟨⟨0, by dsimp; rw [BoundedFormula.realize_top]; trivial⟩,
      fun w _ ↦ (twoPieceArithInterp_interpretsAt w).validAt⟩⟩
  rw [PiecewiseInterpretation.equivRel_iff]; dsimp only [twoPieceArithInterp]
  rw [realize_bdEqual, realize_arithPieceTerm, realize_arithPieceTerm]; rfl

/-- Negative non-tautology witness: a `PiecewiseInterpretation` on `ℕ` failing `ValidIn`. -/
theorem exists_nontrivial_not_validIn_piecewise :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.arithmetic.Structure M)
      (I : Language.arithmetic.PiecewiseInterpretation Language.arithmetic), ¬ I.ValidIn M :=
  ⟨ℕ, inferInstance, inferInstance, ⟨2, ![1, 2], 1, ⊥, fun _ ↦ ⊥, fun _ _ ↦ ⊥,
    fun _ _ _ ↦ ⊥, fun _ _ ↦ ⊥⟩, fun h ↦ by obtain ⟨⟨_, hw⟩, _⟩ := h; exact hw⟩

/-- No finite nonempty `Language.arithmetic`-structure models `FirstOrder.Arithmetic.theoryR`. -/
theorem not_exists_finite_model_theoryR :
    ¬ ∃ (N : Type) (_ : Nonempty N) (_ : Finite N) (_ : Language.arithmetic.Structure N),
      N ⊨ FirstOrder.Arithmetic.theoryR := by
  rintro ⟨N, _, hfin, _, _⟩
  exact not_injective_infinite_finite (FirstOrder.Arithmetic.evalNumeral N)
    FirstOrder.Arithmetic.evalNumeral_injective

/-- Negative non-triviality witness for `PiecewiseInterprets`: the complete theory of `PUnit` in
`Language.empty` does not piecewise-interpret `FirstOrder.Arithmetic.theoryR`. -/
theorem not_piecewiseInterprets_completeTheory_punit_theoryR :
    let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
    ¬ (@Language.completeTheory Language.empty PUnit.{1} _).PiecewiseInterprets
      FirstOrder.Arithmetic.theoryR := fun h ↦
  let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  not_exists_finite_model_theoryR <|
    h.exists_finite_model ⟨PUnit.{1}, inferInstance, inferInstance, Language.emptyStructure,
      ⟨fun _ hσ ↦ hσ⟩⟩

end NonVacuityWitnesses

end PiecewiseExtensions
end FirstOrder.Language
